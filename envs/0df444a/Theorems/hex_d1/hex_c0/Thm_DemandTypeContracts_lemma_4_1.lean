-- Prove2me | Theorems.hex_d1.hex_c0.Thm_DemandTypeContracts_lemma_4_1
-- name    : DemandTypeContracts.lemma_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:05:51.708564+00:00
-- url     : https://prove2.me/theorems/d1c08a37-dd36-5a3c-885f-7992352c8606
-- title:
--   Lemma 4.1 — non-facet-piercing vectors are null
-- statement:
--   For every success-probability function (monotone, values in [0,1]) on a positive number of actions, the real cost vectors that are not facet-piercing form a Lebesgue-null subset of R^n. Facet-piercing means that along the ray α ↦ c/α, α ∈ (0,1), at most two bundles are ever demanded and exactly two only finitely often.
--
--   Differences from the source:
--   - generalization: cost vectors c ∈ [0,∞)^n → all c ∈ R^n; reason: a null subset of R^n meets [0,∞)^n in a null set, so it specializes to the source claim
--   - encoding: R(c) meets the LIP one facet at a time → at most two demanded bundles on the ray and finitely many points with two; reason: a point of the LIP is in the relative interior of exactly one facet iff exactly two bundles are demanded there (proof of Lemma D.2), and the paper notes the intersection is 0-dimensional
--   - reading: a success probability function f : 2^[n] → [0,1] (p. 6) → a monotone function with values in [0,1] (IsSuccessProbability); reason: the paper states on p. 7 that it focuses on monotone set functions; this is the standing universe of every result
-- source:
--   arXiv:2604.15125v1, Lemma 4.1, p. 16

import Definitions.hex_db.hex_ee.Def_DemandTypeContracts_Model

open MeasureTheory

namespace DemandTypeContracts

/-- arXiv:2604.15125v1, Lemma 4.1, p. 16. -/
theorem lemma_4_1 :
    ∀ {n : ℕ}, 0 < n → ∀ f : Valuation n, IsSuccessProbability f →
      volume {c : Price n | ¬ IsFacetPiercing f c} = 0 := by sorry

end DemandTypeContracts
