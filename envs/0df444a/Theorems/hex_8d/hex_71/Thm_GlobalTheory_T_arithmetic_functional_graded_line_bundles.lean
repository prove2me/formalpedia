-- Prove2me | Theorems.hex_8d.hex_71.Thm_GlobalTheory_T_arithmetic_functional_graded_line_bundles
-- name    : GlobalTheory.T.arithmetic_functional_graded_line_bundles
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T07:01:44.444073+00:00
-- url     : https://prove2.me/theorems/8d710f7f-e394-55bc-a13b-c8a05f1e7e3d
-- title:
--   T: arithmetic functional graded line bundles
-- statement:
--   The T construction uses the arithmetic functional graded line bundles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticFunctionalGradedLineBundles.lean#L78-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticFunctionalGradedLineBundles.lean#L78-L106

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_3b.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurveV
import Definitions.hex_e2.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootIdx
import Definitions.hex_1b.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHomogeneousLinPow
import Definitions.hex_68.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicLineBundleInducedArith
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialNumeratorLinearExtension
import Definitions.hex_b2.hex_d6.Def_Development_AutomorphicArithmetic_LocalEmbeddings_RootSymSupport
import Definitions.hex_ae.hex_8e.Def_Development_AutomorphicArithmetic_LocalEmbeddings_NonemptyBunModel
import Definitions.hex_06.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticFunctionalGradedLineBundles
import Theorems.hex_45.hex_b6.Thm_Formalism_FourierDecayAlt_P_Jx10_pull
import Theorems.hex_ad.hex_36.Thm_Formalism_FourierDecayAlt_P_Jx9_pull
import Theorems.hex_a2.hex_4a.Thm_Formalism_L2_SG_RealObj_InfCut_JacobianCoordinates_JL_HaarCore_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_ac.hex_27.Thm_GlobalTheory_Chow_IsBlockHomogeneous_rename
import Theorems.hex_f5.hex_1c.Thm_GlobalTheory_DRFlag_IntStep_pull
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_d5.hex_f0.Thm_GlobalTheory_FlagLocal_Same_pull
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_35.hex_ec.Thm_GlobalTheory_LineNorm_Glue_IsChart_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_6a.hex_69.Thm_GlobalTheory_TrueGeo_ArUniq_Reads_pull
import Theorems.hex_04.hex_a9.Thm_GlobalTheory_TwistTop_Refines_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
open GlobalTheory.CovTestDR
open GlobalTheory.BcEigen
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.SwapTrue GlobalTheory.BcRead

theorem GlobalTheory.T.arithmetic_functional_graded_line_bundles : Hypotheses2 → HypothesesH → RegularAlteration → OnObj fun D O _ _ _ _ => ∀ R : ℝ, 2 ≤ R →
    ∃ (M : ∀ c : O.s.Comp, BunModel O ∅ R c)
      (Φ Ψ : O.s.Comp → MvPolynomial (Σ a : D.what₂.Tau × Bool, Fin (rkB D.what₂.Tau O.N O.j a)) ℝ →ₗ[ℝ] ℝ)
      (κ : O.s.Comp → ℝ),
      (∀ c, IsArFun (fun z : Σ a : D.what₂.Tau × Bool, Fin (rkB D.what₂.Tau O.N O.j a) =>
        VMetric.grLB ((M c).fl z.1) z.2 (((M c).H z.1).pull (M c).π (M c).w)) (O.var c).dim (Φ c)) ∧
      (∀ c, IsGeoFun (fun z : Σ a : D.what₂.Tau × Bool, Fin (rkB D.what₂.Tau O.N O.j a) =>
        VMetric.grLB ((M c).fl z.1) z.2 (((M c).H z.1).pull (M c).π (M c).w)) (O.var c).dim (Ψ c)) ∧
      ∀ P : MvPolynomial (DV.Rt D.what₂.Tau O.Y.N) ℝ,
        O.Y.arDeg ∅ R P = ∑ c, κ c * Φ c (rename (rootIdx D.what₂.Tau O.Y.N O.Y.j) P) ∧
        O.Y.chern P = ∑ c, κ c * Ψ c (rename (rootIdx D.what₂.Tau O.Y.N O.Y.j) P) := by sorry
