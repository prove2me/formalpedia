-- Prove2me | Theorems.hex_c5.hex_ee.Thm_GlobalTheory_RelCotAb_resM_frame
-- name    : GlobalTheory.RelCotAb.resM_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-07T19:30:52.607297+00:00
-- url     : https://prove2.me/theorems/c5ee3964-c18a-5237-8905-c5305d87c8e9
-- title:
--   Rel Cot Ab: res M frame
-- statement:
--   The Rel Cot Ab construction uses the res M frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartSectionTrivialisation.lean#L19-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeriodChartSectionTrivialisation.lean#L19-L28

import Mathlib
import Definitions.hex_0c.hex_a3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsL2OnDiagonalOfIsL2Metric_5bf3b6f86442b8ac
import Definitions.hex_9b.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactUnitPair
import Definitions.hex_7a.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicTranslationSectionSumStatement
import Definitions.hex_b3.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartTranslationLiftStatement
import Definitions.hex_9c.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsHolToPrecomp
import Definitions.hex_9b.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartSectionTrivialisation
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Set Matrix MeasureTheory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.ArInt
open GlobalTheory.LieVB (omega unitSec dUnit)
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe (Fl Pt IsPeriodMap cov per stdLat om0)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.CxForm (IsRegVar hermMat eval₂ bas relCot dRel IsRelAcyclic)
open GlobalTheory GlobalTheory.TorsionForm
open scoped ContDiff Real CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.RelCotAb

theorem GlobalTheory.RelCotAb.resM_frame {S : Scheme.{0}} (A : Over S) [GrpObj A] [QuasiSeparated A.hom] {g : ℕ}
    (hE : GlobalTheory.VB.IsVB (omega A) g) (c₀ : GlobalTheory.VB.Chart (omega A) g) (W₁ : A.left.Opens)
    (hU : c₀.U ≤ unitSec A ⁻¹ᵁ W₁) (h : Fin g → Γ(A.left, W₁)) (hh : ∀ a, c₀.e a = dUnit A hU (h a))
    {T : A.left.Opens} (hT : T ≤ A.hom ⁻¹ᵁ c₀.U)
    (hW' : T ≤ Limits.pullback.diagonal A.hom ⁻¹ᵁ (divMap A ⁻¹ᵁ W₁)) (a : Fin g) :
    GlobalTheory.Twist.resM (relCot A.hom) hT (((c₀.pull hE A.hom).map (relCotIso A)).e a) =
      GlobalTheory.Conormal.d (Limits.pullback.diagonal_fst A.hom) hW' ((divMap A).app W₁ (h a)) := by sorry
