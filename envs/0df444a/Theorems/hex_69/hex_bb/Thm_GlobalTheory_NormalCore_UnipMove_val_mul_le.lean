-- Prove2me | Theorems.hex_69.hex_bb.Thm_GlobalTheory_NormalCore_UnipMove_val_mul_le
-- name    : GlobalTheory.NormalCore.UnipMove.val_mul_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T17:57:29.341597+00:00
-- url     : https://prove2.me/theorems/69bb7248-69fd-50c4-8f6d-9ad7648a209b
-- title:
--   Unip Move: val mul le
-- statement:
--   The Unip Move construction uses the val mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntegralRowSectionExists.lean#L11-L17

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

theorem GlobalTheory.NormalCore.UnipMove.val_mul_le {ϖ : kˣ} (hϖ : IsUnif ϖ) {N : ℕ} (hN : 1 ≤ N) {a b : k}
    (ha : valuation k a ≤ valuation k ((ϖ ^ N : kˣ) : k)) (hb : valuation k b ≤ valuation k ((ϖ ^ N : kˣ) : k)) :
    valuation k (a * b) ≤ valuation k ((ϖ ^ (N + 1) : kˣ) : k) := by sorry
