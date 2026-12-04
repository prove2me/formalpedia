-- Prove2me | Theorems.hex_93.hex_3a.Thm_P2M_GlobalTheory_EndRosati_ros_push__ed250746c023
-- name    : P2M_GlobalTheory_EndRosati_ros_push__ed250746c023
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:05:18.335356+00:00
-- url     : https://prove2.me/theorems/933af441-8e6b-5a82-9aba-c824b06b0040
-- title:
--   P2 M Global Theory End Rosati ros push  ed250746c023: P2 M Global Theory End Rosati ros push  ed250746c023
-- statement:
--   The P2 M Global Theory End Rosati ros push  ed250746c023 construction uses the P2 M Global Theory End Rosati ros push  ed250746c023 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/LocGenOfThickenings.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/LocGenOfThickenings.lean#L68-L72

import Mathlib
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_e6.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RosVal
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e9.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivExternalTensorPowerLineBundle
import Definitions.hex_c0.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TrivOnOfSubsingleton
import Definitions.hex_2d.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsProjByOfIsPullback
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_ae.hex_82.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ComparisonTorusInvariant
import Definitions.hex_89.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RosatiCubicalAdditive
import Definitions.hex_13.hex_03.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UnifPreCAndCoordCorrespond
import Definitions.hex_30.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_LocGenOfThickenings
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.EndRosati
open GlobalTheory.CechPic
variable {S : Scheme.{0}} {A : Over S} [GrpObj A] [IsCommMonObj A]
variable {S' : Scheme.{0}} {j : S' ⟶ S} {E : Over S'} [GrpObj E] [IsCommMonObj E] (p : (Over.map j).obj E ⟶ A)

theorem P2M_GlobalTheory_EndRosati_ros_push__ed250746c023 (hm : ∀ {T : Over S'} (x y : T ⟶ E), push p (x * y) = push p x * push p y)
    {f' g' : E ⟶ E} {f g : A ⟶ A} (hf : push p f' = p ≫ f) (hg : push p g' = p ≫ g) (k : Fin 6) :
    (lift (push p (fst E E)) (push p (snd E E))).left ≫ rosatiφ A f g k = rosatiφ E f' g' k ≫ p.left := by sorry

alias «GlobalTheory».«EndRosati».«ros_push'» := P2M_GlobalTheory_EndRosati_ros_push__ed250746c023
