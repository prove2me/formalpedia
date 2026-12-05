-- Prove2me | Theorems.hex_99.hex_d3.Thm_WeilConjectures_Etale_HenselNoeth_quot_pow_surj
-- name    : WeilConjectures.Etale.HenselNoeth.quot_pow_surj
-- status  : Proved
-- author  : @Idealson
-- created : 2026-11-28T17:33:02.519129+00:00
-- url     : https://prove2.me/theorems/99d328bf-12b8-4062-a5d7-1caa8953378b
-- title:
--   Surjectivity modulo an ideal implies surjectivity modulo its powers
-- statement:
--   Let $A\to S$ be a map of commutative rings and $I\subseteq A$ an ideal such that $A\to S/IS$ is surjective. Then $A\to S/(IS)^n$ is surjective for every $n$.
-- source:
--   Auxiliary lemma of this formalization (standard commutative algebra, no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open scoped TensorProduct
universe u
variable {A S : Type u} [CommRing A] [CommRing S] [Algebra A S] (I : Ideal A)

theorem WeilConjectures.Etale.HenselNoeth.quot_pow_surj (h1 : ∀ s : S, ∃ a : A, s - algebraMap A S a ∈ I.map (algebraMap A S))
    (n : ℕ) (s : S) : ∃ a : A, s - algebraMap A S a ∈ I.map (algebraMap A S) ^ n := by sorry
