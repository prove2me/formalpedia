-- Prove2me | Theorems.hex_86.hex_56.Thm_GlobalTheory_NormalCore_UnipMove_tv_neg_mul_tv
-- name    : GlobalTheory.NormalCore.UnipMove.tv_neg_mul_tv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:57:15.441468+00:00
-- url     : https://prove2.me/theorems/86565731-2bc1-59ab-a520-2e3af6fae2fe
-- title:
--   Unip Move: tv neg mul tv
-- statement:
--   The Unip Move construction uses the tv neg mul tv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L86-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L86-L88

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSectionExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.UnipMove
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.UnipMove.tv_neg_mul_tv {m : ℕ} (a b : Fin m → k) (h : b ⬝ᵥ a = 0) :
    (1 + vecMulVec (-a) b) * (1 + vecMulVec a b) = 1 := by sorry
