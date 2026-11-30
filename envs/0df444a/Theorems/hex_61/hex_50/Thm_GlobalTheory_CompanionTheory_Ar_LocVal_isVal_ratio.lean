-- Prove2me | Theorems.hex_61.hex_50.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_isVal_ratio
-- name    : GlobalTheory.CompanionTheory.Ar.LocVal.isVal_ratio
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:46:56.267618+00:00
-- url     : https://prove2.me/theorems/6150d677-e5d5-5076-974d-318eff52c2d9
-- title:
--   Loc Val: is Val ratio
-- statement:
--   The Loc Val construction uses the is Val ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuationCoordsComplexPoint.lean#L212-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuationCoordsComplexPoint.lean#L212-L220

import Mathlib
import Definitions.hex_6f.hex_bb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_HasMultiplier
import Definitions.hex_57.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValuationCoordsComplexPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LocVal
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable (y : (Σ k, ι k) → Ω) (w : (Σ k, ι k) → ℂ)
variable {y w}

theorem GlobalTheory.CompanionTheory.Ar.LocVal.isVal_ratio (hw : w ∈ Small.ptsOver ℂ (mCoordIdeal y)) (k : K) (c e : ι k)
    (hc : w ⟨k, c⟩ ≠ 0) : IsVal y w (y ⟨k, e⟩ / y ⟨k, c⟩) (w ⟨k, e⟩ / w ⟨k, c⟩) := by sorry
