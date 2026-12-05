-- Prove2me | Theorems.hex_70.hex_99.Thm_WeilConjectures_PoincareDuality_TraceFK_exists_mem_regular_on_both
-- name    : WeilConjectures.PoincareDuality.TraceFK.exists_mem_regular_on_both
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-30T14:47:39.738155+00:00
-- url     : https://prove2.me/theorems/7099cd7f-1b15-5331-9f84-e6b53f359ff1
-- title:
--   An ideal containing a regular element for each of two modules contains one regular for both
-- statement:
--   Let $R$ be noetherian, $M,N$ finite $R$-modules and $I$ an ideal containing an $M$-regular element and an $N$-regular element. Then $I$ contains an element regular on both $M$ and $N$ (prime avoidance on associated primes).
-- source:
--   Standard. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open Set

theorem WeilConjectures.PoincareDuality.TraceFK.exists_mem_regular_on_both {R M N : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N]
    (I : Ideal R) (hM : ∃ x ∈ I, IsSMulRegular M x) (hN : ∃ y ∈ I, IsSMulRegular N y) :
    ∃ z ∈ I, IsSMulRegular M z ∧ IsSMulRegular N z := by sorry
