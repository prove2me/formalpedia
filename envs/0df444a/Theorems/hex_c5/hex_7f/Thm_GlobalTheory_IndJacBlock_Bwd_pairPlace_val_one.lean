-- Prove2me | Theorems.hex_c5.hex_7f.Thm_GlobalTheory_IndJacBlock_Bwd_pairPlace_val_one
-- name    : GlobalTheory.IndJacBlock.Bwd.pairPlace_val_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:42:10.517047+00:00
-- url     : https://prove2.me/theorems/c57f4385-43d5-58ad-ad13-7c168a407270
-- title:
--   Bwd: pair Place val one
-- statement:
--   The Bwd construction uses the pair Place val one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetTwistInducedMemFullRankSpace.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetTwistInducedMemFullRankSpace.lean#L16-L18

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_4d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairInducedEquivProd
import Definitions.hex_40.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistInducedMemFullRankSpace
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
open GlobalTheory GlobalTheory.IndJacBlock GlobalTheory.IndJacBlock.Bwd
open GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.IndTwist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndJacBlock.Bwd.pairPlace_val_one {N : ℕ} (b : Fin 2 → ℕ) (h : b 0 + b 1 = N) (j : Fin (b 1)) :
    ((pairPlace b h ⟨1, j⟩ : Fin N) : ℕ) = b 0 + j := by sorry
