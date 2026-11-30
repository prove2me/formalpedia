-- Prove2me | Theorems.hex_83.hex_1b.Thm_GlobalTheory_PrinTwo_Dilation_isOpen_ball
-- name    : GlobalTheory.PrinTwo.Dilation.isOpen_ball
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T09:59:54.283107+00:00
-- url     : https://prove2.me/theorems/831b1461-d449-4e5f-b0c2-b1b403c37942
-- title:
--   Dilation: is Open ball
-- statement:
--   The Dilation construction uses the is Open ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L15-L24

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_f2.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DilationDifferenceMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel MeasureTheory
open scoped Pointwise
open GlobalTheory GlobalTheory.PrinTwo GlobalTheory.PrinTwo.Dilation
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.PrinTwo.Dilation.isOpen_ball (c : k) (r : kˣ) : IsOpen (ball c r) := by sorry
