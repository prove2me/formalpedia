-- Prove2me | Theorems.hex_cf.hex_85.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_sum_sgn
-- name    : GlobalTheory.CompanionTheory.ConeSecondWeights.sum_sgn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:29:01.15313+00:00
-- url     : https://prove2.me/theorems/cf857429-b06a-5198-90ca-f5de9ec12ddf
-- title:
--   Cone Second Weights: sum sgn
-- statement:
--   The Cone Second Weights construction uses the sum sgn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L73-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L73-L93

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

theorem GlobalTheory.CompanionTheory.ConeSecondWeights.sum_sgn (a : Fin n) : ∑ b, sgn0 a b = 2 * rhoV n a := by sorry
