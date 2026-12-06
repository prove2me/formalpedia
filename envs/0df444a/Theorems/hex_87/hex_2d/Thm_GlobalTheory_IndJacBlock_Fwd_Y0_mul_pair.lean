-- Prove2me | Theorems.hex_87.hex_2d.Thm_GlobalTheory_IndJacBlock_Fwd_Y0_mul_pair
-- name    : GlobalTheory.IndJacBlock.Fwd.Y0_mul_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:12:02.564495+00:00
-- url     : https://prove2.me/theorems/872db0c5-7300-50a5-bac1-70c1b5bd6968
-- title:
--   Fwd: Y0 mul pair
-- statement:
--   The Fwd construction uses the Y0 mul pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedDetTwistPairCharacter.lean#L21-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedDetTwistPairCharacter.lean#L21-L36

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

theorem GlobalTheory.IndJacBlock.Fwd.Y0_mul_pair (b : Fin 2 → ℕ) (p : parab k (pairPlace b (rfl : b 0 + b 1 = _))) :
    Y0 k (b 1) (b 0 + b 1) * (p : GL (Fin (b 0 + b 1)) k).1 =
      (leviProj k (pairPlace b rfl) p 1 : GL (Fin (b 1)) k).1 * Y0 k (b 1) (b 0 + b 1) := by sorry
