-- Prove2me | Theorems.hex_67.hex_99.Thm_GlobalTheory_CompanionTheory_Conc_step
-- name    : GlobalTheory.CompanionTheory.Conc.step
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:33:37.326413+00:00
-- url     : https://prove2.me/theorems/6799fe41-0a00-5c30-8ab3-96b4dd2a0d62
-- title:
--   Conc: step
-- statement:
--   The Conc construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TypedSpaceApproximation.lean#L88-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TypedSpaceApproximation.lean#L88-L104

import Mathlib
import Definitions.hex_98.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_InfinitesimalCharacterGlue
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_53.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOfIsOpenStab
import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_6f.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_SquareIntegrableCovers_SetLIntegralLeOfCover
import Definitions.hex_46.hex_86.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_AutomorphicLipschitz_NiceAut
import Definitions.hex_d2.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UpdateLeUpdate
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLLocalComponentIsUnitaris
import Definitions.hex_27.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundConstantTermStatement
import Definitions.hex_ab.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundOfArchimedeanLipschitzStatement
import Definitions.hex_d1.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousArchimedeanSmoothingStatement
import Definitions.hex_a0.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothingLipschitzBoundStatement
import Definitions.hex_98.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformFamilySmoothingStatement
import Definitions.hex_b9.hex_ba.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundSmoothingStatement
import Definitions.hex_39.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KilledByPolynomialSmoothingStatement
import Definitions.hex_af.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformBoundSiegelSetStatement
import Definitions.hex_1a.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelEigenfunctionBoundStatement
import Definitions.hex_ea.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLatticePointsSiegelStatement
import Definitions.hex_54.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsExponentPolynomialDiscreteStatement
import Definitions.hex_f7.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothingFundamentalDomainIntegralStatement
import Definitions.hex_b3.hex_49.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothingFundamentalDomainBoundStatement
import Definitions.hex_b9.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KernelEigenfunctionEquicontinuousStatement
import Definitions.hex_8b.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsOpenIntegralSubgroupStatement
import Definitions.hex_56.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TypedSpaceApproximation
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_88.hex_c8.Thm_Formalism_SLP_P_step
import Theorems.hex_3e.hex_c2.Thm_GlobalTheory_FockCompare_Chart_sm
import Theorems.hex_d2.hex_29.Thm_GlobalTheory_IterationConvergence_step
import Theorems.hex_e1.hex_26.Thm_GlobalTheory_OscPairDer_step
import Theorems.hex_3d.hex_a3.Thm_GlobalTheory_QuadSymbol_NormIndex_step
import Theorems.hex_fb.hex_ef.Thm_GlobalTheory_RealWeil_Good_sm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_6d.hex_e5.Thm_GlobalTheory_UnitaryTransvection_step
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
open scoped ENNReal
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.Conc
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Conc
variable {K : Type} [Field K] [NumberField K] {n : ℕ}
variable [MeasurableSpace (archGroup K n)] [BorelSpace (archGroup K n)] (ν : Measure (archGroup K n)) [ν.IsHaarMeasure]

theorem GlobalTheory.CompanionTheory.Conc.step {β : archGroup K n → ℝ} (hβ : Ker ν β) {ι : Type} {f : ι → AdelicGLn.AdelicGL K n → ℂ} {m : ℕ → ℝ}
    {r D : ℕ} {κ' κ : ℝ} {p : ι → ℂ[X]} (h0 : 0 < r) (h1 : r < n) (hf : UFam f) (hb : UBnd f m) (hk : κ' < κ)
    (hp : ∀ i, (p i).Monic ∧ (p i).natDegree ≤ D ∧ An.Kill r (sm ν β (f i)) (p i) ∧
      ∀ z, (p i).IsRoot z → ‖z‖ ≤ Real.exp κ') :
    UBnd (fun i => sm ν β (f i)) (Function.update m r (max (m r - 1) κ)) := by sorry
