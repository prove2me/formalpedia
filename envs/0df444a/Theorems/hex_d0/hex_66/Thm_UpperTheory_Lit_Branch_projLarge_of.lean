-- Prove2me | Theorems.hex_d0.hex_66.Thm_UpperTheory_Lit_Branch_projLarge_of
-- name    : UpperTheory.Lit.Branch.projLarge_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T04:48:00.200835+00:00
-- url     : https://prove2.me/theorems/d0667d06-dfce-510a-b93b-45f85c623685
-- title:
--   Branch: proj Large of
-- statement:
--   The Branch construction uses the proj Large of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/RealBranch.lean#L140-L194
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/FockModels/RealBranch.lean#L140-L194

import Definitions.hex_22.hex_8b.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_BranchInput
import Definitions.hex_b1.hex_53.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_RealBands_FunctionalsSeparateFromRealInput
import Definitions.hex_2e.hex_f4.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsStandardIndModule
import Definitions.hex_6e.hex_bc.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WeightOccurrence_Occ
import Definitions.hex_fa.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_SeedBaseCases_SeedBOf
import Definitions.hex_f1.hex_d8.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_SchurFiniteDimensionality_IsFdOfSchurK
import Definitions.hex_3d.hex_73.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_HolomorphicMoments_MomentHigherEstimateHolds
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Definitions.hex_b7.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEigOfLow
import Definitions.hex_a3.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsMatrixCoefficientIntertwiner
import Definitions.hex_84.hex_80.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_FockModels_RealBranch
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell GlobalTheory.SepReal
open scoped InnerProductSpace
open UpperTheory UpperTheory.Lit UpperTheory.Lit.Branch
variable {n : ℕ}
variable {e : Option (Fin n) ≃ Fin (n + 1)} {ε : Fin (n + 1) → Bool} {lam : Fin (n + 1) → ℝ} {ε' : Fin n → Bool}
  {mu : Fin n → ℝ} {B : ℝ}

theorem UpperTheory.Lit.Branch.projLarge_of (hS : PositivityTheory.RgHe.A.SchurEigenProjectionExists) (hB : PositivityTheory.RgHe.A.BigProjP) : ProjLarge := by sorry
