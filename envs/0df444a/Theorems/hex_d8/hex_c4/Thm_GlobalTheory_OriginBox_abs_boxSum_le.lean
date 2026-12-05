-- Prove2me | Theorems.hex_d8.hex_c4.Thm_GlobalTheory_OriginBox_abs_boxSum_le
-- name    : GlobalTheory.OriginBox.abs_boxSum_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T19:25:54.073371+00:00
-- url     : https://prove2.me/theorems/d8c43719-8b11-565b-8e33-8e627ecb1d3f
-- title:
--   Origin Box: abs box Sum le
-- statement:
--   The Origin Box construction uses the abs box Sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsOriginBoxValueExponentLe.lean#L126-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AbsOriginBoxValueExponentLe.lean#L126-L141

import Mathlib
import Definitions.hex_46.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableSetSetOfLe
import Definitions.hex_94.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsOriginBoxValueExponentLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix
noncomputable section
open GlobalTheory GlobalTheory.OriginBox
open GlobalTheory.FunObj GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.RootEx
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
open Classical

theorem GlobalTheory.OriginBox.abs_boxSum_le (G : Grid k) (hs : 1 ≤ G.s) (a a' : ℤ) (N : ℕ)
    (hN : ∀ i j, i ≤ G.m → j ≤ G.m → G.rank (i, j) ≤ N) :
    |∑ j, ∑ v, boxExp G a a' j v| ≤ ((G.m - 1 : ℕ) : ℤ) * ((N : ℤ) * N * ((2 * (G.m : ℤ) + 1) * (|a| + |a'|))) := by sorry
