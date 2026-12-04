-- Prove2me | Theorems.hex_9a.hex_82.Thm_GlobalTheory_PreUnif_IsPullMap_compat
-- name    : GlobalTheory.PreUnif.IsPullMap.compat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:11:03.471413+00:00
-- url     : https://prove2.me/theorems/9a8296cb-7e3f-5cc6-9754-517d6056d432
-- title:
--   Is Pull Map: compat
-- statement:
--   The Is Pull Map construction uses the compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsUniformisationDataBeforeChoice.lean#L197-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsUniformisationDataBeforeChoice.lean#L197-L214

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_10.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_WCompat
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_bd.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceSpecOfIsLocalRing
import Definitions.hex_5a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ConnectedSpaceOfSection
import Definitions.hex_e9.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsCPMapCompCancel
import Definitions.hex_02.hex_42.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EvenCubicUnitEqOne
import Definitions.hex_5c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyMumfordTorusQuotientTowerStatement
import Definitions.hex_25.hex_57.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyAlgebraisationAbelianQuotientTowerStatement
import Definitions.hex_c6.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsWeightPoints
import Definitions.hex_88.hex_86.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TorusCoordinatesCompatOfTorusCompatStatement
import Definitions.hex_71.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGtCoordOfTorusQuotient
import Definitions.hex_6e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_KTrivTorusQuotientTowerAlgebraisationStatement
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_ad.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniformisationDataBeforeChoice
import Theorems.hex_a7.hex_5e.Thm_GlobalTheory_AbLaw_SecOnR_compat
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.UU
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.PreUnif
variable {S S' S'' : Scheme.{0}} {G B : Over S} {G' : Over S'} {G'' : Over S''} [GrpObj G] [IsCommMonObj G]
  [GrpObj B] [IsCommMonObj B] [GrpObj G'] [IsCommMonObj G'] [GrpObj G''] [IsCommMonObj G'']
variable {P : CP G} {M : CP B} {f : S' ⟶ S} {F : G'.left ⟶ G.left} {hF : F ≫ G.hom = G'.hom ≫ f}
  {p : G'.left ⟶ B.left} {hp : p ≫ B.hom = G'.hom ≫ f}
variable {w : LB.Iso (P.L.L.pull F) (M.L.L.pull p)}

theorem GlobalTheory.PreUnif.IsPullMap.compat (hG : GlobalFnsSt) [ConnectedSpace S''] [ConnectedSpace G''.left] {X : Type} [AddCommGroup X]
    [Module.Free ℤ X] (Q : TQ G'' X) {f' : S'' ⟶ S'} {f'' : S'' ⟶ S} {F' : G''.left ⟶ G'.left}
    {F'' : G''.left ⟶ G.left} {p'' : G''.left ⟶ B.left} {hF'' : F'' ≫ G.hom = G''.hom ≫ f''}
    {hp'' : p'' ≫ B.hom = G''.hom ≫ f''} {w'' : LB.Iso (P.L.L.pull F'') (M.L.L.pull p'')}
    (h : IsPullMap P M f F hF p hp w) (h'' : IsPullMap P M f'' F'' hF'' p'' hp'' w'') (hpb : IsGrpPullback G' G f F)
    (hm : F' ≫ G'.hom = G''.hom ≫ f') (ef : f' ≫ f = f'') (eF : F' ≫ F = F'') (ep : F' ≫ p = p'')
    (Z : Scheme.{0}) (x : Z ⟶ G''.left) (z : Z) (j : M.L.L.ι) (k : P.L.L.ι) (hj : p'' (x z) ∈ M.L.L.U j)
    (hk : F'' (x z) ∈ P.L.L.U k) : gw w (x ≫ F') z j (fun _ => k) = gw w'' x z j (fun _ => k) := by sorry
