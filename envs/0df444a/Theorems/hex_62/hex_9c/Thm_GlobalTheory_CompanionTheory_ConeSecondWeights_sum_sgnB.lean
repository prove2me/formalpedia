-- Prove2me | Theorems.hex_62.hex_9c.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_sum_sgnB
-- name    : GlobalTheory.CompanionTheory.ConeSecondWeights.sum_sgnB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:29:13.504133+00:00
-- url     : https://prove2.me/theorems/629c0b49-4ebb-582b-aaf6-319bd5758e8b
-- title:
--   Cone Second Weights: sum sgn B
-- statement:
--   The Cone Second Weights construction uses the sum sgn B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L141-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L141-L148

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

theorem GlobalTheory.CompanionTheory.ConeSecondWeights.sum_sgnB (B : Finset (Fin n × Fin n)) (a : Fin n) :
    ∑ b, sgnB B a b = 2 * (rhoV n a - wtB B a) := by sorry
