-- Prove2me | Theorems.hex_c3.hex_42.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_sum_le_top
-- name    : GlobalTheory.CompanionTheory.RealCount.LemmaH.sum_le_top
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T18:01:23.473169+00:00
-- url     : https://prove2.me/theorems/c342e09f-7065-55cd-a5c3-12613ef1f581
-- title:
--   Lemma H: sum le top
-- statement:
--   The Lemma H construction uses the sum le top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L17-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L17-L29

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

theorem GlobalTheory.CompanionTheory.RealCount.LemmaH.sum_le_top (A : Finset ℕ) : ∀ t : ℕ, (∀ a ∈ A, a < t) →
    2 * ∑ i ∈ A, (i : ℝ) + (A.card : ℝ) * ((A.card : ℝ) + 1) ≤ 2 * (A.card : ℝ) * t := by sorry
