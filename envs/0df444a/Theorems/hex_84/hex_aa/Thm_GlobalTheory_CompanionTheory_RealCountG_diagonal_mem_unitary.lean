-- Prove2me | Theorems.hex_84.hex_aa.Thm_GlobalTheory_CompanionTheory_RealCountG_diagonal_mem_unitary
-- name    : GlobalTheory.CompanionTheory.RealCountG.diagonal_mem_unitary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:31:43.771991+00:00
-- url     : https://prove2.me/theorems/84aa94c3-de54-5852-870c-d284ab4091c6
-- title:
--   Real Count G: diagonal mem unitary
-- statement:
--   The Real Count G construction uses the diagonal mem unitary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiagonalMemUnitary.lean#L90-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiagonalMemUnitary.lean#L90-L98

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_7b.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CliffordHighestWeightVectorStatement
import Definitions.hex_16.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParthasarathyRaoVaradarajanStatement
import Definitions.hex_c6.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightAntitoneOfFiniteDimensionalStable
import Definitions.hex_95.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RangeStable
import Definitions.hex_fa.hex_93.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsDualLieFamilyStatement
import Definitions.hex_d9.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantIntertwinesDualStatement
import Definitions.hex_c0.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteWeightsInvariantHomStatement
import Definitions.hex_dc.hex_00.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsInvariantExtendingStatement
import Definitions.hex_a8.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightsDominatedStatement
import Definitions.hex_bf.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBoundStatement
import Definitions.hex_32.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceFactorTensorDecompStatement
import Definitions.hex_38.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualOperatorCommutesLieStatement
import Definitions.hex_fa.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightTraceFormulaStatement
import Definitions.hex_f6.hex_75.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicWeightsCoefficientStatement
import Definitions.hex_ee.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedTraceWeylCharacterStatement
import Definitions.hex_43.hex_65.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DiagonalMemUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG

theorem GlobalTheory.CompanionTheory.RealCountG.diagonal_mem_unitary {n : ℕ} (z : Fin n → ℂ) (hz : ∀ a, ‖z a‖ = 1) :
    (diagonal z : Matrix (Fin n) (Fin n) ℂ) ∈ Matrix.unitaryGroup (Fin n) ℂ := by sorry
