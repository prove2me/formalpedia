-- Prove2me | Theorems.hex_7f.hex_5f.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockEmbeddingFactors_blockMat_in
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BlockEmbeddingFactors.blockMat_in
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:45:27.520056+00:00
-- url     : https://prove2.me/theorems/7f5f9600-f6fb-533f-82ad-b992a01dec86
-- title:
--   Block Embedding Factors: block Mat in
-- statement:
--   The Block Embedding Factors construction uses the block Mat in property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/BlockEmbeddingFactors.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/BlockEmbeddingFactors.lean#L22-L25

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_59.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockEmbeddingFactors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.BlockEmbeddingFactors
open Formalism.L2.DIV GlobalTheory.FinGL
variable {F : Type} [Field F] {r : ℕ}

theorem GlobalTheory.IndefiniteRowSideFullHecke.BlockEmbeddingFactors.blockMat_in (b : Fin r → ℕ) (c : ℕ) (g : Matrix (Block b c) (Block b c) F) (i j : Block b c) :
    blockMat b c g i.1 j.1 = g i j := by sorry
