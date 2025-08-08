use vstd::prelude::*;

verus! {

pub open spec fn fib(n: nat) -> nat
    decreases n
{
    if n == 0 {
        0
    } else if n == 1 {
        1
    } else {
        fib((n-2) as nat) + fib((n-1) as nat)
    }
}

proof fn fib_is_monotonic(i: nat, j: nat)
    ensures
        i <= j ==> fib(i) <= fib(j)
    decreases
        j
{
    if j == 0 {

    } else {
        fib_is_monotonic(i, (j-1) as nat)
    }
}

pub fn loop_fib(n: u32) -> (res: u32)
    requires
        fib(n as nat) < 0x1_0000_0000,
    ensures
        res == fib(n as nat),
{
    if n == 0 { return 0; }
    if n == 1 { return 1; }

    let mut i = 2;
    let mut a = 0;
    let mut b = 1;

    while(i < n)
        invariant
            fib(n as nat) < 0x1_0000_0000,
            2 <= i <= n,
            a == fib((i-2) as nat),
            b == fib((i-1) as nat),
        decreases
            n - i,
    {
        assert((a as nat) + (b as nat) < 0x1_0000_0000) by {
            fib_is_monotonic(i as nat, n as nat);
        }
        let c = a + b;
        a = b;
        b = c;
        i += 1;
    }
    return a + b;
}

} // verus!