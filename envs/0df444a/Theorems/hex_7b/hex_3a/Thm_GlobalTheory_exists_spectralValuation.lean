-- Prove2me | Theorems.hex_7b.hex_3a.Thm_GlobalTheory_exists_spectralValuation
-- name    : GlobalTheory.exists_spectralValuation
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:26:14.136785+00:00
-- url     : https://prove2.me/theorems/7b3a8afd-ae56-5c1d-ad14-a0f0cdbcd2e2
-- title:
--   Global Theory: exists spectral Valuation
-- statement:
--   The Global Theory construction uses the exists spectral Valuation property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSpectralValuationAlgebraicExtension.lean#L8-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSpectralValuationAlgebraicExtension.lean#L8-L53

import Mathlib
import Definitions.hex_59.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSpectralValuationAlgebraicExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped NNReal TensorProduct
open GlobalTheory
open Polynomial

theorem GlobalTheory.exists_spectralValuation (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (f : AbsoluteValue K ℝ) (hna : IsNonarchimedean f) (hnt : f.IsNontrivial)
    (hc : CompleteSpace (WithAbs f)) :
    ∃ v : Valuation Ω ℝ≥0, (∀ x : K, (v (algebraMap K Ω x) : ℝ) = f x) ∧
      ∀ x : Ω, v x ≤ 1 ↔ ∀ i, f ((minpoly K x).coeff i) ≤ 1 := by sorry
