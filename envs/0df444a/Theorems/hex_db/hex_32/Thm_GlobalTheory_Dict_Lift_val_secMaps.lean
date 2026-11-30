-- Prove2me | Theorems.hex_db.hex_32.Thm_GlobalTheory_Dict_Lift_val_secMaps
-- name    : GlobalTheory.Dict.Lift.val_secMaps
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:03:36.920175+00:00
-- url     : https://prove2.me/theorems/db3244c8-ce79-47ca-9c78-1c79fe8640f6
-- title:
--   Lift: val sec Maps
-- statement:
--   The Lift construction uses the val sec Maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AnFibLift.lean#L198-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/AnFibLift.lean#L198-L213

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_13.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsLiftOfProjective
import Definitions.hex_57.hex_06.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HermitianFormAtFrameLaws
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_67.hex_39.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsHolToFibPtAndCompFibre
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_f4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_VerticalDerivativeInCoordinates
import Definitions.hex_8e.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_AnFibLift
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.Dict GlobalTheory.Dict.Lift

theorem GlobalTheory.Dict.Lift.val_secMaps {X Y Z : Scheme.{0}} {L : LB X} {L' : LB Y} {φ : Y ⟶ X} (w : LB.Iso L' (L.pull φ)) (q : Z ⟶ Y)
    (s : LB.Sec (LB.LinComb L' (K := Fin 1) (fun _ => q) (fun _ => 1)))
    (t : LB.Sec (LB.LinComb (L.pull φ) (K := Fin 1) (fun _ => q) (fun _ => 1)))
    (hst : Formalism.L2.Pj.SecMaps (LB.linCombIso w (K := Fin 1) (fun _ => q) (fun _ => 1)) s t)
    (x : Sp ℂ ⟶ Z) (a : L.ι) (j : L'.ι) (ha : ⊤ ≤ ((x ≫ q) ≫ φ) ⁻¹ᵁ L.U a) (hj : ⊤ ≤ (x ≫ q) ⁻¹ᵁ L'.U j) :
    valAt' x (LB.wchart (L.pull φ) (fun _ : Fin 1 => q) (fun _ _ => a)) (t.f (fun _ _ => a)) =
      wv w (x ≫ q) a j * valAt' x (LB.wchart L' (fun _ : Fin 1 => q) (fun _ => j)) (s.f (fun _ => j)) := by sorry
