-- Prove2me | Theorems.hex_ad.hex_db.Thm_GlobalTheory_RelCotAb_relCotIso_hom_d
-- name    : GlobalTheory.RelCotAb.relCotIso_hom_d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T19:25:43.711612+00:00
-- url     : https://prove2.me/theorems/addb68c5-f5ac-5da5-85a7-ce3cd0b32862
-- title:
--   Rel Cot Ab: rel Cot Iso hom d
-- statement:
--   The Rel Cot Ab construction uses the rel Cot Iso hom d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiCompactUnitPair.lean#L106-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiCompactUnitPair.lean#L106-L119

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_9b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactUnitPair
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LieVB (omega unitSec dUnit sec sec_hom)
open GlobalTheory.CxForm (relCot dRel)
open GlobalTheory.QCoh (pullbackSections)
open GlobalTheory GlobalTheory.RelCotAb
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] [QuasiSeparated A.hom]

theorem GlobalTheory.RelCotAb.relCotIso_hom_d {V : S.Opens} {W : A.left.Opens} (hU : V ≤ unitSec A ⁻¹ᵁ W) {T : A.left.Opens}
    (hT : T ≤ A.hom ⁻¹ᵁ V) {W' : (pullback A.hom A.hom).Opens} (hW' : T ≤ pullback.diagonal A.hom ⁻¹ᵁ W')
    (k : W' ≤ divMap A ⁻¹ᵁ W) (a : Γ(A.left, W)) :
    (relCotIso A).hom.app T (pullbackSections A.hom (omega A) hT (dUnit A hU a)) =
      Conormal.d (pullback.diagonal_fst A.hom) hW' ((divMap A).appLE W W' k a) := by sorry
