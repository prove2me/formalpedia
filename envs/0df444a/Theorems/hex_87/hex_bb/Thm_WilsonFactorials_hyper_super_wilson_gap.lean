-- Prove2me | Theorems.hex_87.hex_bb.Thm_WilsonFactorials_hyper_super_wilson_gap
-- name    : WilsonFactorials.hyper_super_wilson_gap
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T10:12:13.527828+00:00
-- url     : https://prove2.me/theorems/87bb6845-1a3c-5ace-9986-2231f32922a7
-- title:
--   Wilson quotient and Wilson primes from the fourth-power difference of the hyperfactorial and superfactorial
-- statement:
--   For a prime $p>3$, write $H=\prod_{k=1}^{p-1} k^k$, $S=\prod_{k=1}^{p-1} k!$ and $W_p=((p-1)!+1)/p$. Define
--   $$D=3(H^4-S^4)+12p-12p^2+8p^3.$$
--   Then $D\equiv24p^3W_p\pmod{p^4}$. In particular, $p$ is a Wilson prime if and only if $p^4$ divides $D$.
-- source:
--   Direct derivation from factorial reflection and the hyperfactorial–superfactorial product identity. Related Prove2Me results: https://prove2.me/theorems/018778e6-7212-5a2a-b0ef-0b26e237ec6d and https://prove2.me/theorems/f54d084f-3260-548e-9c56-0461aefb4399.

import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.hex_fd.hex_26.Def_WilsonFactorials

theorem WilsonFactorials.hyper_super_wilson_gap (p : ℕ) (hp : p.Prime) (ho : 3 < p) :
    let H := WilsonFactorials.hyperFactorial (p - 1)
    let S := Nat.superFactorial (p - 1)
    let W := ((p - 1).factorial + 1) / p
    let D := 3*((H : ℤ)^4 - (S : ℤ)^4) + 12*p - 12*(p : ℤ)^2 + 8*(p : ℤ)^3
    (D ≡ 24*(p : ℤ)^3*W [ZMOD (p : ℤ)^4]) ∧
    (p^2 ∣ (p - 1).factorial + 1 ↔ D ≡ 0 [ZMOD (p : ℤ)^4]) := by sorry
