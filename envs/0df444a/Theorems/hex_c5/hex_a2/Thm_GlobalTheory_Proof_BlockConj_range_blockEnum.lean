-- Prove2me | Theorems.hex_c5.hex_a2.Thm_GlobalTheory_Proof_BlockConj_range_blockEnum
-- name    : GlobalTheory.Proof.BlockConj.range_blockEnum
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:19:06.31934+00:00
-- url     : https://prove2.me/theorems/c5a206a5-42fd-5567-a45f-b720efe445c8
-- title:
--   Block Conj: range block Enum
-- statement:
--   The Block Conj construction uses the range block Enum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockGLHomConjPermMatrixOfBlocksMatch.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BlockGLHomConjPermMatrixOfBlocksMatch.lean#L9-L14

import Mathlib
import Definitions.hex_b2.hex_70.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BlockProductIsomorphism
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_15.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockGLHomConjPermMatrixOfBlocksMatch
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV GlobalTheory.FinGL GlobalTheory.Parabolic GlobalTheory.IndefiniteRowSideFullHecke.BlockProductIsomorphism
open GlobalTheory GlobalTheory.Proof GlobalTheory.Proof.BlockConj

theorem GlobalTheory.Proof.BlockConj.range_blockEnum {r d : ℕ} (b : Fin r → ℕ) (c : ℕ) (h : (block b c).card = d) (k : Fin r) :
    k ∈ Set.range (blockEnum b c h) ↔ b k = c := by sorry
