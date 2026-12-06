-- Prove2me | Theorems.hex_6c.hex_70.Thm_GlobalTheory_IndJacBlock_Fwd_place_one_val
-- name    : GlobalTheory.IndJacBlock.Fwd.place_one_val
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:14:39.809685+00:00
-- url     : https://prove2.me/theorems/6c70ebec-1ddb-57e7-aafb-d7f6733db7b3
-- title:
--   Fwd: place one val
-- statement:
--   The Fwd construction uses the place one val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedDetTwistPairCharacter.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedDetTwistPairCharacter.lean#L17-L19

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_b0.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedDetTwistPairCharacter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock
noncomputable section
open GlobalTheory GlobalTheory.IndJacBlock GlobalTheory.IndJacBlock.Fwd
open GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.IndTwist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndJacBlock.Fwd.place_one_val (b : Fin 2 → ℕ) (i : Fin (b 1)) :
    ((pairPlace b (rfl : b 0 + b 1 = _) ⟨1, i⟩ : Fin _) : ℕ) = b 0 + i := by sorry
