-- Prove2me | Theorems.hex_6f.hex_c5.Thm_GlobalTheory_NormalCore_UnipMove_val_int_mul
-- name    : GlobalTheory.NormalCore.UnipMove.val_int_mul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T17:55:08.477768+00:00
-- url     : https://prove2.me/theorems/6fc58c90-e477-53af-ab61-bfb74d187077
-- title:
--   Unip Move: val int mul
-- statement:
--   The Unip Move construction uses the val int mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L24-L27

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

theorem GlobalTheory.NormalCore.UnipMove.val_int_mul {ϖ : kˣ} {N : ℕ} {a b : k} (ha : valuation k a ≤ 1)
    (hb : valuation k b ≤ valuation k ((ϖ ^ N : kˣ) : k)) :
    valuation k (a * b) ≤ valuation k ((ϖ ^ N : kˣ) : k) := by sorry
