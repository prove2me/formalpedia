-- Prove2me | Theorems.hex_67.hex_88.Thm_WilsonFactorials_hyper_super_no_uniform_fifth_lift
-- name    : WilsonFactorials.hyper_super_no_uniform_fifth_lift
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T15:18:09.259773+00:00
-- url     : https://prove2.me/theorems/67889b0b-0f4f-5cd1-a5a4-e3646769ebba
-- title:
--   Sharpness of the symmetric Wilson congruence modulo $p^4$ and a lift at $p=11$
-- statement:
--   For a prime $p>3$ let $H=\prod_{k=1}^{p-1}k^k$, $S=\prod_{k=1}^{p-1}k!$, and $W=((p-1)!+1)/p$. Define the error
--   $$D(p)=2+4p^2-8p^3-H^4-S^4-p^2(4W+2pW^2).$$
--   The congruence $D(p)\equiv0\pmod{p^4}$ cannot be strengthened uniformly to modulus $p^5$ with the same expression. In fact $5^4\mid D(5)$ but $D(5)\equiv1875\pmod{5^5}$. The stronger congruence does hold at $p=11$.
-- source:
--   Counterexample to the proposed unchanged extension of the Wilson quotient formula in WilsonFactorials.hyper_super_two_digits, https://prove2.me/theorems/3241800a-1835-5afa-8779-56a9d623f79f. The original theorem only asserts the congruence modulo the fourth power.

import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Factorial.SuperFactorial
import Definitions.hex_fd.hex_26.Def_WilsonFactorials
import Mathlib.Tactic.NormNum.Prime

theorem WilsonFactorials.hyper_super_no_uniform_fifth_lift :
    let D := fun p : ℕ =>
      let H := WilsonFactorials.hyperFactorial (p - 1)
      let S := Nat.superFactorial (p - 1)
      let W := ((p - 1).factorial + 1) / p
      let T := 2+4*(p : ℤ)^2-8*(p : ℤ)^3-((H : ℤ)^4 + (S : ℤ)^4)
      T - (p : ℤ)^2*(4*(W : ℤ)+2*p*(W : ℤ)^2)
    (¬ ∀ p : ℕ, p.Prime → 3 < p → D p ≡ 0 [ZMOD (p : ℤ)^5]) ∧
    D 5 ≡ 0 [ZMOD (5 : ℤ)^4] ∧ D 5 % (5 : ℤ)^5 = 1875 ∧
    Nat.Prime 11 ∧ D 11 ≡ 0 [ZMOD (11 : ℤ)^5] := by sorry
