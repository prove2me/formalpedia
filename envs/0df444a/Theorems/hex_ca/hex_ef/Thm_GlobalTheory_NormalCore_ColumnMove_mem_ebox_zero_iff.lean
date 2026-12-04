-- Prove2me | Theorems.hex_ca.hex_ef.Thm_GlobalTheory_NormalCore_ColumnMove_mem_ebox_zero_iff
-- name    : GlobalTheory.NormalCore.ColumnMove.mem_ebox_zero_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:59:09.467703+00:00
-- url     : https://prove2.me/theorems/caef6cd2-cd78-567c-b627-54e69200b6cc
-- title:
--   Column Move: mem ebox zero iff
-- statement:
--   The Column Move construction uses the mem ebox zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBoxMovedByGl.lean#L35-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentBoxMovedByGl.lean#L35-L37

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_a6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBoxMovedByGl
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

theorem GlobalTheory.NormalCore.ColumnMove.mem_ebox_zero_iff {A D : Type} (ϖ : kˣ) (C X : Matrix A D k) (r : A → D → ℕ) :
    X ∈ ebox ϖ C r ↔ X - C ∈ ebox ϖ 0 r := by sorry
