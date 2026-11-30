-- Prove2me | Theorems.hex_6b.hex_94.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_card_filter_lt
-- name    : GlobalTheory.CompanionTheory.RealCount.LemmaH.card_filter_lt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:01:09.412782+00:00
-- url     : https://prove2.me/theorems/6b944845-3acb-5f32-b781-9206890cde2c
-- title:
--   Lemma H: card filter lt
-- statement:
--   The Lemma H construction uses the card filter lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L290-L293
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DominantEqOfNormGe.lean#L290-L293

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

theorem GlobalTheory.CompanionTheory.RealCount.LemmaH.card_filter_lt {k : ℕ} (hk : k ≤ n) :
    (univ.filter (fun a : Fin n => (a : ℕ) < k)).card = k := by sorry
