-- Prove2me | Theorems.hex_50.hex_a6.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_tri_sum
-- name    : GlobalTheory.CompanionTheory.ConeSecondWeights.tri_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T18:29:13.189711+00:00
-- url     : https://prove2.me/theorems/50a6a47f-befb-5dd6-9456-d47b4ac41063
-- title:
--   Cone Second Weights: tri sum
-- statement:
--   The Cone Second Weights construction uses the tri sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L17-L28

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

theorem GlobalTheory.CompanionTheory.ConeSecondWeights.tri_sum (e : Fin n → Fin n → ℝ) :
    ∑ a, ∑ b, ∑ c, tri e a b c = 3 * ∑ a, (∑ b, e a b) ^ 2 := by sorry
