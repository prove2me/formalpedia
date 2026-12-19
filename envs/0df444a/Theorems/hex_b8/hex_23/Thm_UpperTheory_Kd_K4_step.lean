-- Prove2me | Theorems.hex_b8.hex_23.Thm_UpperTheory_Kd_K4_step
-- name    : UpperTheory.Kd.K4.step
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T18:53:19.163099+00:00
-- url     : https://prove2.me/theorems/b82385a7-882c-5a99-ab3b-ea4a8f9619c2
-- title:
--   K4: step
-- statement:
--   The K4 construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/ProdEqNorm.lean#L231-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/IwahoriReduction/NormProducts/ProdEqNorm.lean#L231-L251

import Definitions.hex_da.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_LUnH
import Definitions.hex_fc.hex_e3.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_CountSpanEqZero
import Definitions.hex_2f.hex_b4.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_RelOfComap
import Definitions.hex_42.hex_ea.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_ExistsOfFixed
import Definitions.hex_15.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HahnPowOrderLeadingCoeff
import Definitions.hex_b6.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteDimensionalLevStatement
import Definitions.hex_86.hex_38.Def_Development_AutomorphicArithmetic_Foundations_IwahoriReduction_NormProducts_ProdEqNorm
import Theorems.hex_bb.hex_42.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_step
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_6d.hex_f6.Thm_Formalism_BehrendSets_Select_step
import Theorems.hex_65.hex_e2.Thm_Formalism_HermitianLattices_Ext_L3_HU_Newton_step
import Theorems.hex_7d.hex_92.Thm_Formalism_L2_SG_Pf_BunEx_Unip_step
import Theorems.hex_8e.hex_ae.Thm_Formalism_L2_Th1_F_ThreeTermRelation_step
import Theorems.hex_3c.hex_de.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_PairEvaluation_step
import Theorems.hex_c9.hex_f6.Thm_Formalism_MainNotions_OrbitPlaces_KG_step
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_89.hex_ae.Thm_GlobalTheory_DRFil_step
import Theorems.hex_0b.hex_b1.Thm_GlobalTheory_FieldSize_Capit_step
import Theorems.hex_90.hex_b1.Thm_GlobalTheory_GLq_Opp_step
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_59.hex_c4.Thm_GlobalTheory_MemLoc_KerAll_step
import Theorems.hex_cd.hex_d1.Thm_GlobalTheory_NewPrime_step
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_PolSpread_Spreads_step
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_SS_Slope_step
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_b5.hex_d0.Thm_GlobalTheory_TateTop_Gen_step
import Theorems.hex_c5.hex_af.Thm_GlobalTheory_ThetaConj_step
import Theorems.hex_26.hex_ca.Thm_GlobalTheory_TwistDet_Coord_step
import Theorems.hex_dd.hex_97.Thm_PI_FinOrdRedOne_Core_step
import Theorems.hex_6c.hex_44.Thm_PI_LocLatSat_UnitaryGroupMassFormula_step
import Theorems.hex_7c.hex_d3.Thm_PI_UnitaryGroupMassFormula_LCG_DIdx_step
import Theorems.hex_f5.hex_c9.Thm_PI_UnitaryGroupMassFormula_QmMove_step
import Theorems.hex_18.hex_4d.Thm_PI_VolSemiDirect_W_Cj_step
import Theorems.hex_3a.hex_09.Thm_PI_VolStabS_OrbR_step
import Theorems.hex_74.hex_c0.Thm_PI_VolStabW_OrbR_step
import Theorems.hex_ef.hex_b3.Thm_PI_WAU_B_step
import Theorems.hex_68.hex_49.Thm_PowMulEqZero_Bridge_CrisLoc_PowMulEqZeroLemmas_step
import Theorems.hex_bb.hex_cd.Thm_UnitOfRootLog_Bridge_CrisLoc_UnitOfRootLemmas_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.Kd.K4 Polynomial
open scoped Matrix MatrixGroups
set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 40000

theorem UpperTheory.Kd.K4.step :
    ∀ {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (X : Tower Ω ε), ∀ (H H' : Subgroup SL(2, ℤ)) (M m m' : ℕ), 0 < M → 0 < m → 0 < m' → CongruenceSubgroup.Gamma M ≤ H' → H' ≤ H → -1 ∉ H →
      (∀ γ ∈ H, ∀ δ ∈ H', γ * δ * γ⁻¹ ∈ H') → ∀ (ι : Type) [Fintype ι] (δ : ι → SL(2, ℤ)), IsTr H' H δ → ∀ f : X.K, LUnH X H m f →
      ∃ f' : X.K, LUnH X H' (m * m') f' ∧ ∃ h : X.K, h ≠ 0 ∧ ∏ i, X.sl (ofSL (δ i)) f' = f * h ^ m := by sorry
