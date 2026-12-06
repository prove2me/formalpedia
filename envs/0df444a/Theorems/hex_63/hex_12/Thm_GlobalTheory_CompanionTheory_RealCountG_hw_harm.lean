-- Prove2me | Theorems.hex_63.hex_12.Thm_GlobalTheory_CompanionTheory_RealCountG_hw_harm
-- name    : GlobalTheory.CompanionTheory.RealCountG.hw_harm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T05:31:14.70986+00:00
-- url     : https://prove2.me/theorems/6312b820-d669-581b-931e-70e734afa15d
-- title:
--   Real Count G: hw harm
-- statement:
--   The Real Count G construction uses the hw harm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiagonalMemUnitary.lean#L28-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DiagonalMemUnitary.lean#L28-L43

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
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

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

theorem GlobalTheory.CompanionTheory.RealCountG.hw_harm {n : ℕ} (lam : Fin n → ℤ) (hl : Antitone lam)
    (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] (E1 E2 : Fin n → Fin n → Module.End ℂ V)
    (σ : Matrix.unitaryGroup (Fin n) ℂ →* (V →ₗ[ℂ] V)) (A : V →ₗ[ℂ] V) (hc : IsCoreMod (infOf lam) E1 E2 σ A)
    (ν : Fin n → ℤ) (v : V) (hv : v ≠ 0) (hh : v ∈ hwSp E1 E2 (wtR ν)) (hdom : DomLE (wtR ν) (m0 lam)) :
    ν ∈ harmZ lam := by sorry
