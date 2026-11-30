-- Prove2me | Theorems.hex_85.hex_2a.Thm_GlobalTheory_CompanionTheory_RealCountG_LemmaHG_abel_le
-- name    : GlobalTheory.CompanionTheory.RealCountG.LemmaHG.abel_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:29:59.765323+00:00
-- url     : https://prove2.me/theorems/852a0737-5da6-4387-bb1f-4670f469572e
-- title:
--   Lemma HG: abel le
-- statement:
--   The Lemma HG construction uses the abel le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicOfNormBound.lean#L13-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HarmonicOfNormBound.lean#L13-L36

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

theorem GlobalTheory.CompanionTheory.RealCountG.LemmaHG.abel_le (n : ℕ) (x u v : ℕ → ℝ) (hx : ∀ i, i + 1 < n → x (i + 1) ≤ x i)
    (hD : ∀ j, j ≤ n → ∑ i ∈ Finset.range j, u i ≤ ∑ i ∈ Finset.range j, v i)
    (hT : ∑ i ∈ Finset.range n, u i = ∑ i ∈ Finset.range n, v i) :
    ∑ i ∈ Finset.range n, x i * u i ≤ ∑ i ∈ Finset.range n, x i * v i := by sorry
