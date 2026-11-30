-- Prove2me | Theorems.hex_d1.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_isUnit_of_locHom_ne_zero
-- name    : GlobalTheory.CompanionTheory.Ar.LocVal.isUnit_of_locHom_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:47:00.032133+00:00
-- url     : https://prove2.me/theorems/d1e838e2-a7dd-4186-9a06-7d887f795728
-- title:
--   Loc Val: is Unit of loc Hom ne zero
-- statement:
--   The Loc Val construction uses the is Unit of loc Hom ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuationCoordsComplexPoint.lean#L200-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuationCoordsComplexPoint.lean#L200-L210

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

theorem GlobalTheory.CompanionTheory.Ar.LocVal.isUnit_of_locHom_ne_zero (hw : w ∈ Small.ptsOver ℂ (mCoordIdeal y)) (a : locRing y w)
    (ha : locHom hw a ≠ 0) : IsUnit a := by sorry
