-- Prove2me | Theorems.hex_52.hex_f3.Thm_GlobalTheory_MultiplicativeTorusSetting_sec_eq_of_value
-- name    : GlobalTheory.MultiplicativeTorusSetting.sec_eq_of_value
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:40:23.418632+00:00
-- url     : https://prove2.me/theorems/52f3149e-58d6-524e-9665-cd1b9223868d
-- title:
--   Multiplicative Torus Setting: sec eq of value
-- statement:
--   The Multiplicative Torus Setting construction uses the sec eq of value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsRankOneNonproperPowerSeries.lean#L70-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsRankOneNonproperPowerSeries.lean#L70-L100

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_80.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllSixAbelianSchemeLawsHold
import Definitions.hex_98.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SplitTorusGenCubical
import Definitions.hex_53.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSemiAbelianPolarised
import Definitions.hex_d6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SurjectiveAppTopOfInjective
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsSemiAbelianAndTqOfIsGt
import Definitions.hex_d3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsRankOneNonproperPowerSeries
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull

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
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.MultiplicativeTorusSetting

theorem GlobalTheory.MultiplicativeTorusSetting.sec_eq_of_value (hT : SecTwistSt) {V : Type} [CommRing V] [IsDomain V]
    (A : PolAV (Spec (CommRingCat.of (FractionRing V)))) {X : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of V)} [Flat p]
    {d : A.A.left ⟶ X} (hd : IsPullback d A.A.hom p (jK V)) {L : LB X} (hL : L.IsLB) (hw : LBIso A.L (L.pull d))
    (e : Spec (CommRingCat.of (FractionRing V)) ⟶ A.A.left) (he : e ≫ A.A.hom = 𝟙 _) (s s' : LB.Sec L)
    (z : Spec (CommRingCat.of (FractionRing V))) (j : L.ι) (hj : (e ≫ d) z ∈ L.U j)
    (hu : IsUnit (gs (e ≫ d) z _ (s.f j))) (h : gs (e ≫ d) z _ (s.f j) = gs (e ≫ d) z _ (s'.f j)) (i : L.ι) :
    s.f i = s'.f i := by sorry
