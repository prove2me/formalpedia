-- Prove2me | Theorems.hex_6b.hex_77.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_dot_wtB
-- name    : GlobalTheory.CompanionTheory.ConeSecondWeights.dot_wtB
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:29:01.172668+00:00
-- url     : https://prove2.me/theorems/6b775728-7614-5d57-a9ef-b61a01f6ad0a
-- title:
--   Cone Second Weights: dot wt B
-- statement:
--   The Cone Second Weights construction uses the dot wt B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L162-L171
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L162-L171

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

theorem GlobalTheory.CompanionTheory.ConeSecondWeights.dot_wtB (f : Fin n → ℝ) (B : Finset (Fin n × Fin n)) :
    ∑ c, f c * wtB B c = ∑ p ∈ B, (f p.1 - f p.2) := by sorry
