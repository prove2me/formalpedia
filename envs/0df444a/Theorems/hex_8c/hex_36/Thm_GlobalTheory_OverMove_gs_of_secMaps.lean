-- Prove2me | Theorems.hex_8c.hex_36.Thm_GlobalTheory_OverMove_gs_of_secMaps
-- name    : GlobalTheory.OverMove.gs_of_secMaps
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:10:30.631494+00:00
-- url     : https://prove2.me/theorems/8c362c80-fdcc-545b-87b2-84b97310f0b1
-- title:
--   Over Move: gs of sec Maps
-- statement:
--   The Over Move construction uses the gs of sec Maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsLevMoveOfFrOver.lean#L52-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/ExistsLevMoveOfFrOver.lean#L52-L86

import Mathlib
import Definitions.hex_18.hex_dd.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThShort
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a9.hex_40.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_CIndBC
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_46.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DivCalc
import Definitions.hex_ef.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsoEqOfMapsAlongSection
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_63.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelMapFibreSimplyTransitive
import Definitions.hex_fc.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SabMapEqOfLevelEq
import Definitions.hex_a3.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjPull
import Definitions.hex_0f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsLevMoveOfFrOver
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.OverMove
variable {X X' Y Y' : Scheme.{0}} {L : LB X} {L' : LB X'}

theorem GlobalTheory.OverMove.gs_of_secMaps {F : X' ⟶ X} (w : LB.Iso L' (L.pull F)) {p : Y ⟶ X} {p' : Y' ⟶ X'} {pm : Y' ⟶ Y}
    (hpm : pm ≫ p = p' ≫ F)
    (s : LB.Sec (LB.LinComb L (K := Fin 1) (fun _ => p) (fun _ => 1)))
    (s' : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => p') (fun _ => 1)))
    (t : LB.Sec (LB.LinComb (L.pull F) (K := Fin 1) (fun _ => p') (fun _ => 1)))
    (h₁ : SecMaps (LB.linCombIso w (K := Fin 1) (fun _ => p') (fun _ => 1)) s' t)
    (h₂ : ∀ (i : Fin 1 → L.ι)
      (h : (LB.LinComb (L.pull F) (K := Fin 1) (fun _ => p') (fun _ => 1)).U (fun _ _ => i 0) ≤
        pm ⁻¹ᵁ (LB.LinComb L (K := Fin 1) (fun _ => p) (fun _ => 1)).U i),
      (pm.appLE _ _ h).hom (s.f i) = t.f (fun _ _ => i 0))
    {Z : Scheme.{0}} (r : Z ⟶ Y') (z : Z) (j : L.ι) (i : L'.ι) (hj : F (p' (r z)) ∈ L.U j) (hi : p' (r z) ∈ L'.U i) :
    gs (r ≫ pm) z _ (s.f (fun _ => j)) = (gw w (r ≫ p') z j i).val * gs r z _ (s'.f (fun _ => i)) := by sorry
