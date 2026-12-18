-- Prove2me | Theorems.hex_cd.hex_15.Thm_FullHolant_Supplement_projective_maximality
-- name    : FullHolant.Supplement.projective_maximality
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-18T06:24:03.345976+00:00
-- url     : https://prove2.me/theorems/cd15ff65-1978-59ad-97db-6a8ee16e4ee9
-- title:
--   Maximality of scalar-closed transfer semigroups over a fixed number field
-- statement:
--   Fix a number field $L$ inside $\mathbb C$. In any nonempty family of multiplicatively closed subsets of $\mathrm{GL}_2(\mathbb C)$ closed under all nonzero scalar multiples, assume every element has finite projective order and admits a scalar multiple with entries in $L$. Then the family has an inclusion-maximal member. This includes families that are not linearly ordered and allows the empty transfer set.
-- source:
--   A polynomial proof of the ascending chain step used in Liu–Meng–Wang, Lemma F.6.11 and Theorem F.6.1, https://arxiv.org/pdf/2610.00081#page=52. Uses the formalized bound on projective orders from Lemma F.6.11.

import Mathlib

namespace FullHolant.Supplement
theorem projective_maximality (L : IntermediateField ℚ ℂ) [FiniteDimensional ℚ L]
    (C : Set (Set (Matrix Bool Bool ℂ))) (hne : C.Nonempty)
    (hs : ∀ S ∈ C, ∀ T ∈ S, ∀ c : ℂ, c ≠ 0 → c • T ∈ S)
    (hm : ∀ S ∈ C, ∀ T ∈ S, ∀ U ∈ S, T * U ∈ S)
    (hu : ∀ S ∈ C, ∀ T ∈ S, IsUnit T.det)
    (hl : ∀ S ∈ C, ∀ T ∈ S, ∃ c : ℂ, c ≠ 0 ∧ ∀ i j, c * T i j ∈ L)
    (ho : ∀ S ∈ C, ∀ T ∈ S, ∃ n : ℕ, 0 < n ∧ ∃ c : ℂ, T^n = c • 1) :
    ∃ S ∈ C, ∀ R ∈ C, ¬ S ⊂ R := by sorry
end FullHolant.Supplement
