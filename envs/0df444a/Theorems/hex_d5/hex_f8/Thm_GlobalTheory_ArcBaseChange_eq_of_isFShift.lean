-- Prove2me | Theorems.hex_d5.hex_f8.Thm_GlobalTheory_ArcBaseChange_eq_of_isFShift
-- name    : GlobalTheory.ArcBaseChange.eq_of_isFShift
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:22:52.607862+00:00
-- url     : https://prove2.me/theorems/d5f81a7a-2155-55c4-bdf5-9457f8a4e44e
-- title:
--   Arc Base Change: eq of is FShift
-- statement:
--   The Arc Base Change construction uses the eq of is FShift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsArcGenericFibrePointsBaseChange.lean#L190-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsArcGenericFibrePointsBaseChange.lean#L190-L195

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_4f.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FormalThetaSumShiftPeriodDiv
import Definitions.hex_a2.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsExtensionPullOver
import Definitions.hex_40.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsArcGenericFibrePointsBaseChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
open GlobalTheory GlobalTheory.ArcBaseChange
open GlobalTheory.FieldBaseChange GlobalTheory.Points
variable {O : Type} [CommRing O] [StarRing O] (A : AnArc O)

theorem GlobalTheory.ArcBaseChange.eq_of_isFShift (k : ℕ) [NeZero k] (α : A.X) (th : (Fin A.gB → ℂ) → ℂ) (la : A.La) (z : A.V) (F : ℂ⸨X⸩)
    (h : IsFShift A k α th la z F) : F = A.FSumShift k α th la z := by sorry
