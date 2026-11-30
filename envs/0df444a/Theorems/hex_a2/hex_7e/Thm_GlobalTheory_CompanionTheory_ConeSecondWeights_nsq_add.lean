-- Prove2me | Theorems.hex_a2.hex_7e.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_nsq_add
-- name    : GlobalTheory.CompanionTheory.ConeSecondWeights.nsq_add
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:29:00.082256+00:00
-- url     : https://prove2.me/theorems/a27e5e14-37ad-58e6-91b9-749b46518f80
-- title:
--   Cone Second Weights: nsq add
-- statement:
--   The Cone Second Weights construction uses the nsq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L188-L191
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L188-L191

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

theorem GlobalTheory.CompanionTheory.ConeSecondWeights.nsq_add (x y : Fin n → ℝ) : nsq (x + y) = nsq x + 2 * ∑ a, x a * y a + nsq y := by sorry
