-- Prove2me | Theorems.hex_c1.hex_d2.Thm_GlobalTheory_LevelCoverCompare_ptOver_iff_charts
-- name    : GlobalTheory.LevelCoverCompare.ptOver_iff_charts
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:44:36.360047+00:00
-- url     : https://prove2.me/theorems/c1d2709f-6aa4-5cc5-bdae-792f711b7f6a
-- title:
--   Level Cover Compare: pt Over iff charts
-- statement:
--   The Level Cover Compare construction uses the pt Over iff charts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/GeometricLiftsOfFrames.lean#L45-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/GeometricLiftsOfFrames.lean#L45-L76

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_93.hex_83.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_DeltaDatumCombinedCoefficient
import Definitions.hex_0c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdmissibleFalseIffFirstInvariant
import Definitions.hex_0e.hex_47.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdmissibleSmulIffOfCoprime
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFramedPointBaseChangeAlgebraMap
import Definitions.hex_13.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointReducedFromTestRing
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeometricLiftsOfFrames
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019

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
open GlobalTheory GlobalTheory.LevelCoverCompare
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.IndefiniteRowSideFullHecke.LevelSpanSeparation hiding zetaM
open GlobalTheory.IndefiniteRowSideFullHecke.DeltaDatumCombinedCoefficient
attribute [local instance] Over.cartesianMonoidalCategory
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {q : Y ⟶ X} {q' : Y' ⟶ X'} {pm : Y' ⟶ Y}

theorem GlobalTheory.LevelCoverCompare.ptOver_iff_charts (h : pm ≫ q = q' ≫ F) (w : LB.Iso L' (L.pull F)) (k : ℤ)
    (s' : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => q') (fun _ => k)))
    (s : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => q) (fun _ => k))) :
    PtOver w pm k s' s ↔ ∀ (i : L.ι) (j : L'.ι) (W : Y'.Opens)
      (h₁ : W ≤ pm ⁻¹ᵁ (LB.LinComb L (K := Fin 1) (fun _ => q) (fun _ => k)).U fun _ => i)
      (h₂ : W ≤ (LB.LinComb L' (K := Fin 1) (fun _ => q') (fun _ => k)).U fun _ => j)
      (h₃ : W ≤ q' ⁻¹ᵁ (LB.div (L.pull F) L').U (fun _ => i, j)),
      (pm.appLE _ W h₁).hom (s.f fun _ => i) =
        ((res h₃ (pullU q' _ (w.s (fun _ => i, j))) ^ k : Γ(Y', W)ˣ) : Γ(Y', W)) *
          (Y'.presheaf.map (homOfLE h₂).op).hom (s'.f fun _ => j) := by sorry
