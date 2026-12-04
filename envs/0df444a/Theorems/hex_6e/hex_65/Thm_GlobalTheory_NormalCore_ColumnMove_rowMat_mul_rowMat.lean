-- Prove2me | Theorems.hex_6e.hex_65.Thm_GlobalTheory_NormalCore_ColumnMove_rowMat_mul_rowMat
-- name    : GlobalTheory.NormalCore.ColumnMove.rowMat_mul_rowMat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:58:00.747501+00:00
-- url     : https://prove2.me/theorems/6e651b5f-ab81-5453-ac16-9f4f73d7e9ba
-- title:
--   Column Move: row Mat mul row Mat
-- statement:
--   The Column Move construction uses the row Mat mul row Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBoxMovedByGl.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBoxMovedByGl.lean#L19-L22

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

theorem GlobalTheory.NormalCore.ColumnMove.rowMat_mul_rowMat {d : ℕ} (j₀ : Fin d) (b c : Fin d → k) (hc : c j₀ = 0) :
    rowMat j₀ c * rowMat j₀ b = 0 := by sorry
