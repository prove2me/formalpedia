-- Prove2me | Theorems.hex_b9.hex_34.Thm_UpperTheory_Lit_Bur_BurPos_frame_normal
-- name    : UpperTheory.Lit.Bur.BurPos.frame_normal
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T23:24:14.803369+00:00
-- url     : https://prove2.me/theorems/b934f3d3-6ffd-5ca2-89b5-4ef2e25a236a
-- title:
--   Bur Pos: frame normal
-- statement:
--   The Bur Pos construction uses the frame normal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/RankLeOneOfDep.lean#L74-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/RankLeOneOfDep.lean#L74-L118

import Mathlib
import Definitions.hex_34.hex_29.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_BurGapOfHyp
import Definitions.hex_c7.hex_1d.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGapAlt
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_a9.hex_14.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_Choice
import Definitions.hex_03.hex_31.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ExistsIsCayleyUIff
import Definitions.hex_32.hex_d2.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HermitianFormPosCongruentIdentity
import Definitions.hex_1e.hex_70.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_IsFrameExistsIsotropicDualColumns
import Definitions.hex_94.hex_92.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_HyperbolicFrameCongruentSplitHermGram
import Definitions.hex_d6.hex_99.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SylvesterInertiaSignFormCongrSplitHermitian
import Definitions.hex_a0.hex_1c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_ContIrredCompactUnitaryGroupRepIsUnitarizable
import Definitions.hex_76.hex_b0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_IrreducibleUnitaryRepIsoHarishChandraType
import Definitions.hex_aa.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_ContragredientConjDefiniteUnitaryIsContIrred
import Definitions.hex_13.hex_b0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SmoothVecConjugateUnitaryGroupIff
import Definitions.hex_d2.hex_bb.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SobolevContOfConjGramForm
import Definitions.hex_9a.hex_7f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_CasselmanWallachContFiniteSumSobolevForms
import Definitions.hex_02.hex_bc.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_MemBesselUnipotentRadicalOfMemCoordGroup
import Definitions.hex_69.hex_9b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_IsometryConjMapsUnipotentRadical
import Definitions.hex_54.hex_7d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_BlockEmbedConjIsUnitaryEmbedding
import Definitions.hex_be.hex_4d.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SmoothVecStableUnderUnitaryGroup
import Definitions.hex_a2.hex_9c.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_RankLeOneOfDep
import Theorems.hex_a9.hex_eb.Thm_CompanionTheory_D_gk_admitted_CholeskyDecomposition_Adapted_herm
import Theorems.hex_22.hex_bd.Thm_Formalism_FourierDecayAlt_P_HermitianFormFactor_Frame_herm
import Theorems.hex_8f.hex_a2.Thm_Formalism_MainNotions_InterlacingSignCuts_PSDK_herm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Bur UpperTheory.Lit.Bur.BurPos
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec

theorem UpperTheory.Lit.Bur.BurPos.frame_normal {m r : ℕ} {J : Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ} {J₀ : Matrix (Fin m) (Fin m) ℂ}
    {F : Matrix (Fin (2 * r + m + 1)) (Fin m) ℂ} {e : Matrix (Fin (2 * r + m + 1)) (Fin r) ℂ}
    {z : Fin (2 * r + m + 1) → ℂ} (hf : IsFrame J J₀ F e z) (hz : (Formalism.QuantumDeterminants.herm J z z).re < 0)
    (hp : ∀ x : Fin m → ℂ, x ≠ 0 → 0 < (Formalism.QuantumDeterminants.herm J₀ x x).re) :
    ∃ (Q Qi : Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ) (A Ai : Matrix (Fin m) (Fin m) ℂ) (t : ℝ),
      Q * Qi = 1 ∧ Qi * Q = 1 ∧ A * Ai = 1 ∧ Ai * A = 1 ∧ Aᴴ * J₀ * A = 1 ∧ Qᴴ * J * Q = Formalism.QuantumDeterminants.Hpk m r ∧
      Q * colE m r = e ∧ Q * colW m r = F * A ∧ 0 < t ∧
      Q *ᵥ ((t : ℂ) • Formalism.QuantumDeterminants.bvec (Formalism.QuantumDeterminants.wI m r (Fin.last m))) = z := by sorry
