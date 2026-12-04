-- Prove2me | Theorems.hex_9a.hex_ec.Thm_GlobalTheory_NormalCore_mem_ebox_add_iff
-- name    : GlobalTheory.NormalCore.mem_ebox_add_iff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:26:15.344238+00:00
-- url     : https://prove2.me/theorems/9aeca488-b861-5981-90e2-dc93c8448352
-- title:
--   Normal Core: mem ebox add iff
-- statement:
--   The Normal Core construction uses the mem ebox add iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RefinedBoxDisjointCover.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RefinedBoxDisjointCover.lean#L13-L15

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_31.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EboxIsClopen
import Definitions.hex_e7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinedBoxDisjointCover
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
open GlobalTheory GlobalTheory.NormalCore
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.mem_ebox_add_iff {A D : Type} (ϖ : kˣ) (C x Y : Matrix A D k) (r : A → D → ℕ) :
    Y ∈ ebox ϖ (C + x) r ↔ Y - C ∈ ebox ϖ x r := by sorry
