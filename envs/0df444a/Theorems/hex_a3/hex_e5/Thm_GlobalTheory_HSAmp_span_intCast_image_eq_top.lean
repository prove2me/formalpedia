-- Prove2me | Theorems.hex_a3.hex_e5.Thm_GlobalTheory_HSAmp_span_intCast_image_eq_top
-- name    : GlobalTheory.HSAmp.span_intCast_image_eq_top
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:12:06.253576+00:00
-- url     : https://prove2.me/theorems/a3e5e231-b654-5d1e-9bc0-0060c6a48859
-- title:
--   HSAmp: span int Cast image eq top
-- statement:
--   The HSAmp construction uses the span int Cast image eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntNearOfClosureShort.lean#L8-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntNearOfClosureShort.lean#L8-L34

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_75.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntNearOfClosureShort
import Theorems.hex_1d.hex_5e.Thm_GlobalTheory_SS_OrdProd_InSpan_closure

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MeasureTheory GlobalTheory.HSAmp
open scoped ComplexOrder Matrix
open GlobalTheory GlobalTheory.HSAmp

theorem GlobalTheory.HSAmp.span_intCast_image_eq_top {ι : Type} [Fintype ι] [DecidableEq ι] (T : Set (ι → ℤ))
    (hT : AddSubgroup.closure T = ⊤) :
    Submodule.span ℝ ((fun z : ι → ℤ => fun i => (z i : ℝ)) '' T) = ⊤ := by sorry
