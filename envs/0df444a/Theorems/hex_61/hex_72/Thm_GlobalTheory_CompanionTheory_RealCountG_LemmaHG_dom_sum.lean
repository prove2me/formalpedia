-- Prove2me | Theorems.hex_61.hex_72.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_dom_sum
-- name    : GlobalTheory.CompanionTheory.RealCountG.LemmaHG.dom_sum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:05:19.963484+00:00
-- url     : https://prove2.me/theorems/61729891-478f-5615-a8ac-cc10d50d73cc
-- title:
--   Lemma HG: dom sum
-- statement:
--   The Lemma HG construction uses the dom sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicOfNormBound.lean#L242-L334
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicOfNormBound.lean#L242-L334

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

theorem GlobalTheory.CompanionTheory.RealCountG.LemmaHG.dom_sum (n : ℕ) (ν L : ℕ → ℝ) (C : ℝ) (hν : ∀ i, i + 1 < n → ν (i + 1) ≤ ν i)
    (hL : ∀ i, i + 1 < n → L (i + 1) ≤ L i)
    (hP : ∀ j, j ≤ n → ∑ i ∈ Finset.range j, ν i ≤ ∑ i ∈ Finset.range j, (L i + C - 2 * (i : ℝ)))
    (hT : ∑ i ∈ Finset.range n, ν i = ∑ i ∈ Finset.range n, (L i + C - 2 * (i : ℝ)))
    (I : Finset ℕ) (hI : ∀ i ∈ I, i < n) :
    ∑ i ∈ I, (ν i + (i : ℝ)) ≤ ∑ i ∈ Finset.range I.card, (L i + C - 2 * (i : ℝ) + (i : ℝ)) := by sorry
