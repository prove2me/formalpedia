-- Prove2me | Theorems.hex_c4.hex_4b.Thm_GlobalTheory_CompanionTheory_PcFc_rank_fromBlocks_ge
-- name    : GlobalTheory.CompanionTheory.PcFc.rank_fromBlocks_ge
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T00:49:59.720352+00:00
-- url     : https://prove2.me/theorems/c44b00d8-b36e-5493-b0ae-cb9674ebdf4c
-- title:
--   Pc Fc: rank from Blocks ge
-- statement:
--   The Pc Fc construction uses the rank from Blocks ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankDirectSumHermitianLt.lean#L10-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RankDirectSumHermitianLt.lean#L10-L32

import Mathlib
import Definitions.hex_51.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeanTransport
import Definitions.hex_c9.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankDirectSumHermitianLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw GlobalTheory.CompanionTheory.PcFc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcFc

theorem GlobalTheory.CompanionTheory.PcFc.rank_fromBlocks_ge {K : Type*} [Field K] {ρ p : ℕ} (a : Matrix (Fin ρ) (Fin ρ) K)
    (ha : a.det ≠ 0) (c : Matrix (Fin p) (Fin p) K) (hc : c ≠ 0) :
    ρ + 1 ≤ (Matrix.fromBlocks a 0 0 c).rank := by sorry
