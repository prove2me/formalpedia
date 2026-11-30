-- Prove2me | Theorems.hex_61.hex_1d.Thm_GlobalTheory_ArcBaseChange_sval_pullM
-- name    : GlobalTheory.ArcBaseChange.sval_pullM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:23:50.275023+00:00
-- url     : https://prove2.me/theorems/611de802-40a3-57eb-a948-93831b5fb2dc
-- title:
--   Arc Base Change: sval pull M
-- statement:
--   The Arc Base Change construction uses the sval pull M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsArcGenericFibrePointsBaseChange.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsArcGenericFibrePointsBaseChange.lean#L58-L64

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
variable {K F : Type} [Field K] [Field F] {X Y Y' Z : Scheme.{0}}
variable {π : Y ⟶ Sp K} {π' : Y' ⟶ Sp F} {f : K →+* F} {p : Y' ⟶ Y} (hp : p ≫ π = π' ≫ spMap f)
  {L : LB Z} {q : Y ⟶ Z} {q' : Y' ⟶ Z} (hq : q' = p ≫ q)

theorem GlobalTheory.ArcBaseChange.sval_pullM (m : ℕ) (s : SecM π L q m) (x : Sp K ⟶ Y) (x' : Sp F ⟶ Y') (hx : x' ≫ p = spMap f ≫ x)
    (j : L.ι) (h : ⊤ ≤ (x' ≫ q') ⁻¹ᵁ L.U j) :
    ArcPts.sval (show SecP L q' m from pullM hp hq m s) x' j = f (ArcPts.sval (show SecP L q m from s) x j) := by sorry
