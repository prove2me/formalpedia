-- Prove2me | Theorems.hex_4a.hex_ba.Thm_GlobalTheory_T_unipotent_radical_three_block_standard
-- name    : GlobalTheory.T.unipotent_radical_three_block_standard
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:29:30.307487+00:00
-- url     : https://prove2.me/theorems/4aba0ffe-2da8-5c66-bbd4-189dfa5065cc
-- title:
--   T: unipotent radical three block standard
-- statement:
--   The T construction uses the unipotent radical three block standard property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalThreeBlockStandardStatement.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentRadicalThreeBlockStandardStatement.lean#L7-L9

import Mathlib
import Definitions.hex_29.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalThreeBlockStandard
import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalThreeBlockStandardStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unipotent_radical_three_block_standard : ∀ (k : Type) [Field k] (d : ℕ) (h2 : 2 ≤ d) (u : GL (Fin d) k),
    u ∈ unipRad k (place3 h2) → GlobalTheory.JacBlock₂.IsUnipStd u := by sorry
