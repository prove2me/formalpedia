-- Prove2me | Theorems.hex_76.hex_d9.Thm_GlobalTheory_NormalCore_box_eq_ebox
-- name    : GlobalTheory.NormalCore.box_eq_ebox
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T17:21:12.466248+00:00
-- url     : https://prove2.me/theorems/76d9db5c-030f-5683-b9f2-8a99f59c7268
-- title:
--   Normal Core: box eq ebox
-- statement:
--   The Normal Core construction uses the box eq ebox property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledBoxRadiiAtEntry.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScaledBoxRadiiAtEntry.lean#L16-L17

import Mathlib
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_d5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubMemTwistSpan
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.NormalCore
open GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.NormalCore.box_eq_ebox {A D : Type} (ϖ : kˣ) (C : Matrix A D k) (e : A → ℕ) :
    GlobalTheory.RankCoinv.box ϖ C e = ebox ϖ C (fun i _ => e i) := by sorry
