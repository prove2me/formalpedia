-- Prove2me | Theorems.hex_53.hex_1b.Thm_GlobalTheory_ParIndex_blockPartitionOf_eq_twoBlock
-- name    : GlobalTheory.ParIndex.blockPartitionOf_eq_twoBlock
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T21:40:52.461024+00:00
-- url     : https://prove2.me/theorems/531b419b-d816-556d-bd53-0cee43ba627a
-- title:
--   Par Index: block Partition Of eq two Block
-- statement:
--   The Par Index construction uses the block Partition Of eq two Block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockPartitionOfEqTwoBlock.lean#L27-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BlockPartitionOfEqTwoBlock.lean#L27-L33

import Mathlib
import Definitions.hex_b8.hex_eb.Def_Formalism_LocalToGlobal_Divisibility_DefGroup
import Definitions.hex_c5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BlockPartitionOfEqTwoBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.L2.DIV
open GlobalTheory GlobalTheory.ParIndex
variable {κ : Type} [CommRing κ] {n r : ℕ}

theorem GlobalTheory.ParIndex.blockPartitionOf_eq_twoBlock {t : ℕ} (hn : n = r + t) : (blkOf r t : Fin n → ℕ) = blk2 r := by sorry
