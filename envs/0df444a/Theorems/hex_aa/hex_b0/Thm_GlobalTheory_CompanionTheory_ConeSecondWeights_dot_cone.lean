-- Prove2me | Theorems.hex_aa.hex_b0.Thm_GlobalTheory_CompanionTheory_ConeSecondWeights_dot_cone
-- name    : GlobalTheory.CompanionTheory.ConeSecondWeights.dot_cone
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:29:13.905155+00:00
-- url     : https://prove2.me/theorems/aab0a1e0-f8e7-508e-be4c-dea36c2df17d
-- title:
--   Cone Second Weights: dot cone
-- statement:
--   The Cone Second Weights construction uses the dot cone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L173-L186
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConeNoSecondWeights.lean#L173-L186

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

theorem GlobalTheory.CompanionTheory.ConeSecondWeights.dot_cone (f : Fin n → ℝ) (c : Fin n → Fin n → ℕ) (Q : Fin n → ℝ)
    (hQ : ∀ x, Q x = ∑ a, ∑ b, (c a b : ℝ) * ((if x = a then 1 else 0) - (if x = b then 1 else 0))) :
    ∑ x, f x * Q x = ∑ a, ∑ b, (c a b : ℝ) * (f a - f b) := by sorry
