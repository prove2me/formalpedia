-- Prove2me | Theorems.hex_77.hex_0d.Thm_GlobalTheory_UnipRadThree_blk_place3_val
-- name    : GlobalTheory.UnipRadThree.blk_place3_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:14:44.581826+00:00
-- url     : https://prove2.me/theorems/770d59b3-8e88-54b8-88c8-ae6970ab0f32
-- title:
--   Unip Rad Three: blk place3 val
-- statement:
--   The Unip Rad Three construction uses the blk place3 val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalThreeBlockStandard.lean#L7-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalThreeBlockStandard.lean#L7-L17

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_29.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalThreeBlockStandard
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock
open GlobalTheory GlobalTheory.UnipRadThree

theorem GlobalTheory.UnipRadThree.blk_place3_val {d : ℕ} (h2 : 2 ≤ d) (i : Fin d) :
    ((blk (place3 h2) i : Fin 3) : ℕ) = GlobalTheory.JacBlock₂.blk i := by sorry
