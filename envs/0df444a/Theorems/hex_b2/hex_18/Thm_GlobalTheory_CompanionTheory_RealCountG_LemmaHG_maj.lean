-- Prove2me | Theorems.hex_b2.hex_18.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_maj
-- name    : GlobalTheory.CompanionTheory.RealCountG.LemmaHG.maj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:05:19.884265+00:00
-- url     : https://prove2.me/theorems/b218ae42-2b5c-561b-92a0-c9812a058a11
-- title:
--   Lemma HG: maj
-- statement:
--   The Lemma HG construction uses the maj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicOfNormBound.lean#L86-L240
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicOfNormBound.lean#L86-L240

import Mathlib
import Definitions.hex_ec.hex_3e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_HighestVectorsRegularLine
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Definitions.hex_25.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HarmonicOfNormBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCountG
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG GlobalTheory.CompanionTheory.RealCountG.LemmaHG
open GlobalTheory.CompanionTheory.RealCount.LemmaH

theorem GlobalTheory.CompanionTheory.RealCountG.LemmaHG.maj (S : Finset ℕ) (n : ℕ) : ∀ m p, p + m = n → ∃ c : ℕ → ℝ,
    (∀ a, p ≤ a → a < n → 0 ≤ c a) ∧
    (∀ a b, p ≤ a → a ≤ b → b < n → c b ≤ c a) ∧
    (∀ j, p ≤ j → j ≤ n → (cnt S p j : ℝ) ≤ ∑ i ∈ Finset.Ico p j, c i) ∧
    (∑ i ∈ Finset.Ico p n, c i = cnt S p n) ∧
    (∀ f : ℝ, (∀ j, p < j → j ≤ n → (cnt S p j : ℝ) ≤ f * ((j : ℝ) - p)) → ∀ a, p ≤ a → a < n → c a ≤ f) ∧
    (∑ a ∈ S.filter (fun a => p ≤ a ∧ a < n), (a : ℝ) + ∑ i ∈ Finset.range (cnt S p n), ((p : ℝ) + i) ≤
      2 * ∑ i ∈ Finset.Ico p n, (i : ℝ) * c i) := by sorry
