-- Prove2me | Theorems.hex_b0.hex_ca.Thm_GlobalTheory_IndJacBlock_Bwd_leviProj_eq_of_lastRows_intertwine
-- name    : GlobalTheory.IndJacBlock.Bwd.leviProj_eq_of_lastRows_intertwine
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:42:44.989356+00:00
-- url     : https://prove2.me/theorems/b0cad04a-c600-5437-b9ba-64ecfd28403d
-- title:
--   Bwd: levi Proj eq of last Rows intertwine
-- statement:
--   The Bwd construction uses the levi Proj eq of last Rows intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetTwistInducedMemFullRankSpace.lean#L61-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetTwistInducedMemFullRankSpace.lean#L61-L70

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_4d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairInducedEquivProd
import Definitions.hex_40.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistInducedMemFullRankSpace
import Theorems.hex_ba.hex_7a.Thm_GlobalTheory_IndJacBlock_block_size_pair_sum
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
noncomputable section
open GlobalTheory GlobalTheory.IndJacBlock GlobalTheory.IndJacBlock.Bwd
open GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.IndTwist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.IndJacBlock.Bwd.leviProj_eq_of_lastRows_intertwine {n d : ℕ} (hnd : n ≤ d) (b : parab k (pairPlace (b2 n d) (block_size_pair_sum hnd)))
    {D : GL (Fin n) k} (hD : FullRankCoinv.Y0 k n d * (b : GL (Fin d) k).1 = D.1 * FullRankCoinv.Y0 k n d) :
    (show GL (Fin n) k from leviProj k _ b 1) = D := by sorry
