-- Prove2me | Theorems.hex_b3.hex_05.Thm_GlobalTheory_NormalCore_ColumnMove_rowMat_neg
-- name    : GlobalTheory.NormalCore.ColumnMove.rowMat_neg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:59:08.898709+00:00
-- url     : https://prove2.me/theorems/b3050b29-544a-5120-bb47-145e18549e21
-- title:
--   Column Move: row Mat neg
-- statement:
--   The Column Move construction uses the row Mat neg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBoxMovedByGl.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBoxMovedByGl.lean#L24-L26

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

theorem GlobalTheory.NormalCore.ColumnMove.rowMat_neg {d : ℕ} (j₀ : Fin d) (b : Fin d → k) : rowMat j₀ (-b) = - rowMat j₀ b := by sorry
