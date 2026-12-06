-- Prove2me | Theorems.hex_94.hex_1d.Thm_P2M_GlobalTheory_CompanionTheory_RealCountG_CharDec_sum_single__2738ff672531
-- name    : P2M_GlobalTheory_CompanionTheory_RealCountG_CharDec_sum_single__2738ff672531
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:29:21.391476+00:00
-- url     : https://prove2.me/theorems/941de828-b582-57d9-b3cf-59fd3b828b50
-- title:
--   P2 M Global Theory Companion Theory Real Count G Char Dec sum single  2738ff672531: P2 M Global Theory Companion Theory Real Count G Char Dec sum single  2738ff672531
-- statement:
--   The P2 M Global Theory Companion Theory Real Count G Char Dec sum single  2738ff672531 construction uses the P2 M Global Theory Companion Theory Real Count G Char Dec sum single  2738ff672531 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualWeightTraceFormula.lean#L110-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DualWeightTraceFormula.lean#L110-L116

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_da.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SumMemOfStable
import Definitions.hex_21.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryEuclideanModelStatement
import Definitions.hex_84.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieActionStatement
import Definitions.hex_35.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightAntitoneOfFiniteDimensionalStableStatement
import Definitions.hex_38.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualOperatorCommutesLieStatement
import Definitions.hex_b9.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHighestWeightInInvariantSubmoduleStatement
import Definitions.hex_ce.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightOfUnitaryDerivativeStatement
import Definitions.hex_4a.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntertwinerEqZeroOfVanishOnHighestStatement
import Definitions.hex_94.hex_45.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HighestWeightIntegralOfUnitaryStatement
import Definitions.hex_c2.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualWeightTraceFormula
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.CharDec
variable {n : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_RealCountG_CharDec_sum_single__2738ff672531 {M : Type*} [AddCommGroup M] [Module ℂ M] (x : Fin n → Fin n → M) (a b : Fin n) (c : ℂ) :
    ∑ i, ∑ j, (Matrix.single a b c : Matrix (Fin n) (Fin n) ℂ) i j • x i j = c • x a b := by sorry

alias «GlobalTheory».«CompanionTheory».«RealCountG».«CharDec».«sum_single'» := P2M_GlobalTheory_CompanionTheory_RealCountG_CharDec_sum_single__2738ff672531
