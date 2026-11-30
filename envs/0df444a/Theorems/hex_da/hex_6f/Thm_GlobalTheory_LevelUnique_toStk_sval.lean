-- Prove2me | Theorems.hex_da.hex_6f.Thm_GlobalTheory_LevelUnique_toStk_sval
-- name    : GlobalTheory.LevelUnique.toStk_sval
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T00:31:43.344132+00:00
-- url     : https://prove2.me/theorems/da6fdc0f-6b4b-5749-81fd-3645927d97ac
-- title:
--   Level Unique: to Stk sval
-- statement:
--   The Level Unique construction uses the to Stk sval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorsionEqOfSameRatios.lean#L129-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TorsionEqOfSameRatios.lean#L129-L136

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_e3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_LinearIndependentOfIsExtension
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_b5.hex_87.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOfSameRatios
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory GlobalTheory.LevelUnique
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.H1
  ReciprocityTheory.ChartRestriction.G.H1.SectionArithmetic ReciprocityTheory.ChartRestriction.G.H1.SquareUnits GlobalTheory.ThetaScalar

theorem GlobalTheory.LevelUnique.toStk_sval {F : Type} [Field F] {X Y : Scheme.{0}} {L : LB X} {q : Y ⟶ X} {m : ℕ} (u : ArcPts.SecP L q m)
    (r : Sp F ⟶ Y) (z : Sp F) {J} (hJ : Good L z J) (j : L.ι) (hj : ⊤ ≤ (r ≫ q) ⁻¹ᵁ L.U j) :
    toStk z (ArcPts.sval u r j) =
      (trF (L := L) (fun _ : Fin 1 => q) (fun _ => (m : ℤ)) r z (fun _ => j) (fun _ => J (r ≫ q))).val *
        sval u r z J := by sorry
