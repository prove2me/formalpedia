-- Prove2me | Theorems.hex_81.hex_8e.Thm_GlobalTheory_IndefiniteRowSideFullHecke_BlockEmbeddingFactors_blockEmb_in
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.BlockEmbeddingFactors.blockEmb_in
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:45:28.588425+00:00
-- url     : https://prove2.me/theorems/818e2280-b78b-5fba-8bc4-55bca09dab0b
-- title:
--   Block Embedding Factors: block Emb in
-- statement:
--   The Block Embedding Factors construction uses the block Emb in property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/BlockEmbeddingFactors.lean#L51-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/BlockEmbeddingFactors.lean#L51-L57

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.BlockEmbeddingFactors.blockEmb_in (b : Fin r → ℕ) (c : ℕ) {d : ℕ} (h : Fintype.card (Block b c) = d) (g : GL (Fin d) F)
    (i j : Fin d) :
    ((blockEmb b c h g : GL (Fin r) F) : Matrix (Fin r) (Fin r) F) (monoEquivOfFin (Block b c) h i).1
      (monoEquivOfFin (Block b c) h j).1 = (g : Matrix (Fin d) (Fin d) F) i j := by sorry
