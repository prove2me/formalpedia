-- Prove2me | Theorems.hex_c0.hex_e3.Thm_GlobalTheory_IndJacBlock_Fwd_deltaHalf_two_blocks
-- name    : GlobalTheory.IndJacBlock.Fwd.deltaHalf_two_blocks
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:14:26.126735+00:00
-- url     : https://prove2.me/theorems/c0e3cdaa-6aa8-5b4f-9813-194a04ff0fe7
-- title:
--   Fwd: delta Half two blocks
-- statement:
--   The Fwd construction uses the delta Half two blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedDetTwistPairCharacter.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InducedDetTwistPairCharacter.lean#L38-L47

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

theorem GlobalTheory.IndJacBlock.Fwd.deltaHalf_two_blocks (b : Fin 2 → ℕ) (g : Levi k (fun j : Fin 2 => Fin (b j))) :
    ((deltaHalf k (fun j : Fin 2 => Fin (b j)) g : ℂˣ) : ℂ) =
      apow (gdet (g 0)) ((b 1 : ℂ) / 2) * apow (gdet (g 1)) (-(b 0 : ℂ) / 2) := by sorry
