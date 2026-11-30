-- Prove2me | Theorems.hex_92.hex_23.Thm_GlobalTheory_PrinTwo_DiffSpan_elemDiff_dilate
-- name    : GlobalTheory.PrinTwo.DiffSpan.elemDiff_dilate
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:56:03.136384+00:00
-- url     : https://prove2.me/theorems/92234793-d922-4884-9af3-e04ce5466938
-- title:
--   Diff Span: elem Diff dilate
-- statement:
--   The Diff Span construction uses the elem Diff dilate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceSpanLeStableSubspace.lean#L68-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DifferenceSpanLeStableSubspace.lean#L68-L71

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_43.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BallIndicatorSmallerBallsSumStatement
import Definitions.hex_7e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferenceSpanLeStableSubspace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.DiffSpan
open GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.DiffSpan.elemDiff_dilate (c c' : k) (r a : kˣ) :
    (fun x => elemDiff c c' r ((a : k) * x)) =
      elemDiff (((a⁻¹ : kˣ) : k) * c) (((a⁻¹ : kˣ) : k) * c') (a⁻¹ * r) := by sorry
