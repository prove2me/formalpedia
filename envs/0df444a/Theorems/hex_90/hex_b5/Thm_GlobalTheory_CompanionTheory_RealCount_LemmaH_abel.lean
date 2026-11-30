-- Prove2me | Theorems.hex_90.hex_b5.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_abel
-- name    : GlobalTheory.CompanionTheory.RealCount.LemmaH.abel
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:01:38.937976+00:00
-- url     : https://prove2.me/theorems/90b5b3ee-d8b3-510d-a7d5-55dc5d37ccac
-- title:
--   Lemma H: abel
-- statement:
--   The Lemma H construction uses the abel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L199-L220
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L199-L220

import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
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
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.LemmaH

theorem GlobalTheory.CompanionTheory.RealCount.LemmaH.abel (z d : ℕ → ℝ) (N : ℕ) (hz : ∀ i, i < N → 1 ≤ z i - z (i + 1))
    (hD : ∀ j, j ≤ N + 1 → 0 ≤ ∑ i ∈ Finset.range j, d i) :
    ∀ m, m ≤ N → z m * ∑ i ∈ Finset.range (m + 1), d i +
      ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range (j + 1), d i ≤ ∑ i ∈ Finset.range (m + 1), z i * d i := by sorry
