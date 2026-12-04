-- Prove2me | Theorems.hex_5b.hex_d8.Thm_GlobalTheory_NormalCore_ColumnMove_one_add_rowMat_mul_neg
-- name    : GlobalTheory.NormalCore.ColumnMove.one_add_rowMat_mul_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:58:56.037879+00:00
-- url     : https://prove2.me/theorems/5bd871f7-e730-5d4f-8cfc-9ba97f7eb4ca
-- title:
--   Column Move: one add row Mat mul neg
-- statement:
--   The Column Move construction uses the one add row Mat mul neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBoxMovedByGl.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBoxMovedByGl.lean#L28-L33

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_a6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBoxMovedByGl
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.ColumnMove
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.ColumnMove.one_add_rowMat_mul_neg {d : ℕ} (j₀ : Fin d) (b : Fin d → k) (hb : b j₀ = 0) :
    (1 + rowMat j₀ b) * (1 + rowMat j₀ (-b)) = 1 := by sorry
