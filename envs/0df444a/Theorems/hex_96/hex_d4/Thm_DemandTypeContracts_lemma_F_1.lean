-- Prove2me | Theorems.hex_96.hex_d4.Thm_DemandTypeContracts_lemma_F_1
-- name    : DemandTypeContracts.lemma_F_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:06:25.596637+00:00
-- url     : https://prove2.me/theorems/96d420a7-4259-5987-8dbf-58d7076248bc
-- title:
--   Lemma F.1 — exponentially many crossed facets outside ASC
-- statement:
--   For an anonymous, dimensionally invariant demand-type family with an exact cover family V that is not contained in ASC, there are nonnegative set functions f_n, nonnegative cost vectors c_n and constants κ > 0 and N such that for every n ≥ N the contract ray R(c_n) meets the LIP of f_n at finitely many parameters α ∈ (0,1), each of them a point of a facet with normal in V_n, and at least 2^(κ√n) of them.
--
--   Differences from the source:
--   - reading: 2^{Omega(sqrt n)} facets → there exist kappa>0 and N such that every n≥N has at least 2^(kappa sqrt n) crossed facets; reason: this is the standard uniform meaning of the printed asymptotic notation and the proof supplies such constants after its dimension shift
--   - encoding: the number of facets crossed by R(c_n) → the number of parameters α at which R(c_n) meets the LIP, each in the relative interior of a facet; reason: a facet is convex, so the ray, which meets the LIP finitely often, crosses each facet at most once
--   - generalization: an exact demand-cover family → exact over all nonnegative set functions or over the monotone ones; reason: the construction uses only V_n; both readings are covered
-- source:
--   arXiv:2604.15125v1, Lemma F.1, p. 33

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma F.1, p. 33. The facets crossed by `R(c_n)` are counted through
the parameters `α ∈ (0,1)` at which the ray meets the LIP: there are finitely many, each is a
point of a facet whose normal lies in `V_n`, and there are at least `2^{κ√n}` of them. -/
theorem lemma_F_1 :
    ∀ (C : ClassFamily) (V : CoverFamily),
      (IsExactCoverFamily C V ∨ IsMonotoneExactCoverFamily C V) →
      IsAnonymous V → IsDimensionallyInvariant V →
      ¬ (∀ n, 0 < n → ∀ f : Valuation n, f ∈ C n → IsASC f) →
      ∃ (f : (n : ℕ) → Valuation n) (c : (n : ℕ) → Price n)
          (kappa : ℝ) (N : ℕ),
        0 < kappa ∧ ∀ n, N ≤ n → 0 < n →
          NonnegativeValuation (f n) ∧ priceNonnegative (c n) ∧
          (rayLIPParameters (f n) (c n)).Finite ∧
          (∀ alpha ∈ rayLIPParameters (f n) (c n), ∃ v ∈ V n, v ≠ 0 ∧
            IsFacetPointWithNormal (f n) (rayPrice (c n) alpha) v) ∧
          Real.rpow 2 (kappa * Real.sqrt n) ≤ (rayLIPParameters (f n) (c n)).ncard := by sorry

end DemandTypeContracts
