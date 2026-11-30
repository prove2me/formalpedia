-- Prove2me | Theorems.hex_95.hex_a9.Thm_GlobalTheory_CompanionTheory_Ar_LocVal_homog_coordProd
-- name    : GlobalTheory.CompanionTheory.Ar.LocVal.homog_coordProd
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:46:46.704249+00:00
-- url     : https://prove2.me/theorems/95a988ed-820a-477a-bf8e-49d52577b371
-- title:
--   Loc Val: homog coord Prod
-- statement:
--   The Loc Val construction uses the homog coord Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuationCoordsComplexPoint.lean#L61-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ValuationCoordsComplexPoint.lean#L61-L76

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

theorem GlobalTheory.CompanionTheory.Ar.LocVal.homog_coordProd (C : ∀ k, ι k) (d : K → ℕ) :
    IsMultiHomog (∏ k, (X ⟨k, C k⟩ : MRing ι) ^ d k) d := by sorry
