-- Prove2me | Theorems.hex_af.hex_de.Thm_GlobalTheory_T_det_twist_induced_mem_full_rank_space
-- name    : GlobalTheory.T.det_twist_induced_mem_full_rank_space
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:54:13.636087+00:00
-- url     : https://prove2.me/theorems/afde2306-34a9-51df-b529-b877de2d492d
-- title:
--   T: det twist induced mem full rank space
-- statement:
--   The T construction uses the det twist induced mem full rank space property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetTwistInducedMemFullRankSpaceStatement.lean#L7-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetTwistInducedMemFullRankSpaceStatement.lean#L7-L11

import Mathlib
import Definitions.hex_40.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistInducedMemFullRankSpace
import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_09.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistInducedMemFullRankSpaceStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.det_twist_induced_mem_full_rank_space : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n d : ℕ) (hnd : n ≤ d) (ν : kˣ →* ℂˣ)
    (F : IndSp (pairPlace (b2 n d) (block_size_pair_sum hnd)) (ofChar (pairChar k (b2 n d) (chi2 k ν)))),
    GlobalTheory.FullRankCoinv.IndTwist.detTw d (-((n : ℂ) / 2)) F.1.1 ∈ GlobalTheory.FullRankCoinv.indSp k n d ν := by sorry
