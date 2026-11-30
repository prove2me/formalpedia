-- Prove2me | Theorems.hex_51.hex_48.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_nsq_sub
-- name    : GlobalTheory.CompanionTheory.ConeSecondWeights.nsq_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:29:00.004134+00:00
-- url     : https://prove2.me/theorems/51484a22-2dfa-5e38-be84-a0385bd67869
-- title:
--   Cone Second Weights: nsq sub
-- statement:
--   The Cone Second Weights construction uses the nsq sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L193-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L193-L196

import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeNoSecondWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeSecondWeights
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.ConeSecondWeights.nsq_sub (x y : Fin n → ℝ) : nsq (x - y) = nsq x - 2 * ∑ a, x a * y a + nsq y := by sorry
