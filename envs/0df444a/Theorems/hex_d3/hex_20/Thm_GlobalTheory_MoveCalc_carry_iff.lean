-- Prove2me | Theorems.hex_d3.hex_20.Thm_GlobalTheory_MoveCalc_carry_iff
-- name    : GlobalTheory.MoveCalc.carry_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:55:39.902214+00:00
-- url     : https://prove2.me/theorems/d320c98f-3a2f-5c79-a9b9-0aacc0f0257e
-- title:
--   Move Calc: carry iff
-- statement:
--   The Move Calc construction uses the carry iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FramedPointMoveCalculus.lean#L47-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UnitaryExistence/FramedPointMoveCalculus.lean#L47-L78

import Mathlib
import Definitions.hex_8a.hex_7f.Def_Formalism_LocalToGlobal_ProjectiveLattices_NormsFree
import Definitions.hex_e8.hex_51.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegPFree
import Definitions.hex_bf.hex_79.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegQFree
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_62.hex_df.Def_Formalism_LocalToGlobal_ProjectiveLattices_ChartDirectionsIntegral
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_c3.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointMoveCalculus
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MoveCalc
variable {X Y Y' Y'' : Scheme.{0}} {L : LB X} {F : X ⟶ X}

theorem GlobalTheory.MoveCalc.carry_iff (w : LB.Iso L (L.pull F)) {p : Y ⟶ X} {p' : Y' ⟶ X} {pm : Y ⟶ Y'} (hpm : pm ≫ p' = p ≫ F)
    (a : Fam L p) (a' : Fam L p') :
    (∀ (i j : L.ι) (W : Y.Opens), W = p ⁻¹ᵁ ((LB.div (L.pull F) L).U ((fun _ => i), j)) →
      ∀ (h₀ : W ≤ p ⁻¹ᵁ ((LB.div (L.pull F) L).U ((fun _ => i), j)))
        (h₁ : W ≤ pm ⁻¹ᵁ LB.wchart L (fun _ : Fin 1 => p') (fun _ => i))
        (h₂ : W ≤ LB.wchart L (fun _ : Fin 1 => p) (fun _ => j)),
      (pm.appLE (LB.wchart L (fun _ : Fin 1 => p') (fun _ => i)) W h₁).hom (a' (fun _ => i)) =
        (p.appLE ((LB.div (L.pull F) L).U ((fun _ => i), j)) W h₀).hom (Units.val (w.s ((fun _ => i), j))) *
          (Y.presheaf.map (homOfLE h₂).op).hom (a (fun _ => j))) ↔ Carry w pm a a' := by sorry
