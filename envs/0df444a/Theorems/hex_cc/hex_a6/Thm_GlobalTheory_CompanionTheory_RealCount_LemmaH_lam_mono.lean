-- Prove2me | Theorems.hex_cc.hex_a6.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_lam_mono
-- name    : GlobalTheory.CompanionTheory.RealCount.LemmaH.lam_mono
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:01:43.399156+00:00
-- url     : https://prove2.me/theorems/cca6eb5d-4ea9-5e52-ad71-fc5dbc3753cb
-- title:
--   Lemma H: lam mono
-- statement:
--   The Lemma H construction uses the lam mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L314-L324
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L314-L324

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
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.RealCount.LemmaH.lam_mono (lam : Fin n → ℤ) (hl : StrictAnti lam) {a b : Fin n} (hab : a ≤ b) :
    lam b + ((b : ℕ) : ℤ) ≤ lam a + ((a : ℕ) : ℤ) := by sorry
