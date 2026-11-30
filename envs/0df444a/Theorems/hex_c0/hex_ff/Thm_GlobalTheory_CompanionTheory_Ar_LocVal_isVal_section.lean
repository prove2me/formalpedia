-- Prove2me | Theorems.hex_c0.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_isVal_section
-- name    : GlobalTheory.CompanionTheory.Ar.LocVal.isVal_section
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:47:01.636009+00:00
-- url     : https://prove2.me/theorems/c0ff0ffc-bbc8-5295-be67-1cfb2bd2bdd0
-- title:
--   Loc Val: is Val section
-- statement:
--   The Loc Val construction uses the is Val section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuationCoordsComplexPoint.lean#L222-L252
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuationCoordsComplexPoint.lean#L222-L252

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

theorem GlobalTheory.CompanionTheory.Ar.LocVal.isVal_section (hw : w ∈ Small.ptsOver ℂ (mCoordIdeal y)) {a : K → ℤ} {s : Ω} {v : ℂ}
    {C : ∀ k, ι k} (hv : Small.HasVal y a s w v) (hC : ∀ k, w ⟨k, C k⟩ ≠ 0) :
    IsVal y w (s * ∏ k, y ⟨k, C k⟩ ^ (-a k)) (v * ∏ k, w ⟨k, C k⟩ ^ (-a k)) := by sorry
