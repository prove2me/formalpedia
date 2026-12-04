-- Prove2me | Theorems.hex_55.hex_ff.Thm_GlobalTheory_NormalCore_isCompact_ebox
-- name    : GlobalTheory.NormalCore.isCompact_ebox
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:59:10.01046+00:00
-- url     : https://prove2.me/theorems/55ffee24-e409-57ea-872c-d6fc05e0f6d4
-- title:
--   Normal Core: is Compact ebox
-- statement:
--   The Normal Core construction uses the is Compact ebox property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EboxIsClopen.lean#L33-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EboxIsClopen.lean#L33-L37

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_31.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EboxIsClopen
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

theorem GlobalTheory.NormalCore.isCompact_ebox {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {A D : Type} [Fintype A] [Fintype D] (ϖ : kˣ) (C : Matrix A D k) (r : A → D → ℕ) :
    IsCompact (ebox ϖ C r) := by sorry
