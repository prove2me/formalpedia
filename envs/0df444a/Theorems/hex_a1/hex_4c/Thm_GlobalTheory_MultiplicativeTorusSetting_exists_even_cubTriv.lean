-- Prove2me | Theorems.hex_a1.hex_4c.Thm_GlobalTheory_MultiplicativeTorusSetting_exists_even_cubTriv
-- name    : GlobalTheory.MultiplicativeTorusSetting.exists_even_cubTriv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T16:39:53.725703+00:00
-- url     : https://prove2.me/theorems/a14ce877-6eab-59df-a315-d9d503eca53d
-- title:
--   Multiplicative Torus Setting: exists even cub Triv
-- statement:
--   The Multiplicative Torus Setting construction uses the exists even cub Triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsRankOneNonproperPowerSeries.lean#L183-L229
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsRankOneNonproperPowerSeries.lean#L183-L229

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

theorem GlobalTheory.MultiplicativeTorusSetting.exists_even_cubTriv {k : Type} [Field k] {X : Type} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
    {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {G₀ : Over (Spec (CommRingCat.of k))} [GrpObj G₀]
    [IsCommMonObj G₀] (i : splitTorus (Spec (CommRingCat.of k)) X ≅ G₀) [IsMonHom i.hom] {P : CP G} {P₀ : CP G₀}
    {f : Spec (CommRingCat.of k) ⟶ S} {F : G₀.left ⟶ G.left} {hF : F ≫ G.hom = G₀.hom ≫ f}
    {w : LB.Iso P₀.L.L (P.L.L.pull F)} (hw : IsCPMap P₀ P f F hF w) (s : LB.Sec P.L.L)
    (hu : ∀ (y : G₀.left) (J), Good P.L.L y J → IsUnit (gs F y _ (s.f (J F))))
    (hs : ∀ (Z : Scheme.{0}) (r : Z ⟶ G.left) (z : Z) (J), Good P.L.L z J →
      gs (r ≫ (ι[G]).left) z _ (s.f (J (r ≫ (ι[G]).left))) = (val P.sym r z J).val * gs r z _ (s.f (J r))) :
    ∃ σ : CubTriv P₀.c i.hom, σ.Even := by sorry
