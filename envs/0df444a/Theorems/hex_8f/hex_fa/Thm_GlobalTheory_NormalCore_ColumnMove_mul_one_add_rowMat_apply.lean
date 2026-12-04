-- Prove2me | Theorems.hex_8f.hex_fa.Thm_GlobalTheory_NormalCore_ColumnMove_mul_one_add_rowMat_apply
-- name    : GlobalTheory.NormalCore.ColumnMove.mul_one_add_rowMat_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:59:00.955247+00:00
-- url     : https://prove2.me/theorems/8ffa9ef5-1628-5e2b-a9fe-37519f04ba42
-- title:
--   Column Move: mul one add row Mat apply
-- statement:
--   The Column Move construction uses the mul one add row Mat apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBoxMovedByGl.lean#L14-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBoxMovedByGl.lean#L14-L17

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

theorem GlobalTheory.NormalCore.ColumnMove.mul_one_add_rowMat_apply {n d : ℕ} (j₀ : Fin d) (b : Fin d → k) (Y : Matrix (Fin n) (Fin d) k)
    (i : Fin n) (j : Fin d) : (Y * (1 + rowMat j₀ b) : Matrix (Fin n) (Fin d) k) i j = Y i j + Y i j₀ * b j := by sorry
