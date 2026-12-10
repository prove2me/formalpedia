-- Prove2me | Theorems.hex_71.hex_43.Thm_GlobalTheory_CompanionTheory_ThetaAutoPf_exists_bound
-- name    : GlobalTheory.CompanionTheory.ThetaAutoPf.exists_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T08:43:48.389904+00:00
-- url     : https://prove2.me/theorems/714342d8-e265-50a3-bb08-5de6bc0d26ad
-- title:
--   Theta Auto Pf: exists bound
-- statement:
--   The Theta Auto Pf construction uses the exists bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaAutomorphicOfConvergence.lean#L32-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaAutomorphicOfConvergence.lean#L32-L47

import Mathlib
import Definitions.hex_ed.hex_8d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_CoefDataExists
import Definitions.hex_e6.hex_bb.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SiegelWeilSchrodinger_SiegelWeilUnitarySchrodingerLit
import Definitions.hex_c7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionUnitary
import Definitions.hex_ce.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SiegelParabolicUnnMatrixBlockUpperTriangular
import Definitions.hex_af.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SiegelWeil__EisensteinMaximalParabolic_ba70374362366937
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AbsThetaIntegralLeSobolevSeminormStatement
import Definitions.hex_07.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableThetaKernelWeilRange
import Definitions.hex_b1.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SobolevSeminormWeilThetaPolynomialInHeight
import Definitions.hex_d9.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelMulConjCuspFormIntegrableOn
import Definitions.hex_e8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDetRoot
import Definitions.hex_5d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsCommonLevelSobolevBoundWeilCompact
import Definitions.hex_bd.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSobolevBoundThetaPointwise
import Definitions.hex_99.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaSobolevSeminormSubTendstoZeroOfWordsUnif
import Definitions.hex_f3.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsWeilDatumDoubledOfSchrodingerFormulas
import Definitions.hex_be.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ContinuousWeilSchrodingerStandardUnnEvalZero
import Definitions.hex_f6.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaKernelEqTsumSchrodingerFunctionStatement
import Definitions.hex_03.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StandardUnitaryChartMemRationalIffStatement
import Definitions.hex_38.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaAutomorphicOfConvergence
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_84.hex_a7.Thm_GlobalTheory_AdLat_Translate_exists_bound
import Theorems.hex_f0.hex_80.Thm_GlobalTheory_CuspRep_exists_bound
import Theorems.hex_50.hex_6e.Thm_GlobalTheory_IsoMeanSmear_exists_bound
import Theorems.hex_87.hex_ee.Thm_GlobalTheory_SW_SiegelSum_exists_bound
import Theorems.hex_fc.hex_6c.Thm_GlobalTheory_ThetaAllChar_exists_bound
import Theorems.hex_09.hex_d0.Thm_GlobalTheory_ThetaSchurBdd_exists_bound
import Theorems.hex_c6.hex_90.Thm_GlobalTheory_UnitaryTheta_KerSum_exists_bound
import Theorems.hex_d5.hex_aa.Thm_GlobalTheory_WeilVacMove_exists_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Topology Filter GlobalTheory.Size
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ThetaAutoPf
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {S T : HSp D} {χS χT : (AE D)ˣ →* Circle}
  {om : GA D S × GA D T →* Module.End ℂ (WO S T → ℂ)}

theorem GlobalTheory.CompanionTheory.ThetaAutoPf.exists_bound (hom : IsWeilDatumO ψ S T χS χT om) (hθ : IsInfFam θ) {μ : Measure (WO S T)} {𝓕 : Set (WO S T)}
    (hμ : IsCovolOne (ratL T S) μ 𝓕) {K : Set (GA D S)} (hK : IsCompact K) {f : WO S T → ℂ}
    (hf : IsThetaFunO ψ S T f) :
    ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ x ∈ K, ∀ w, ‖om (x, 1) f w‖ₑ ≤ M := by sorry
