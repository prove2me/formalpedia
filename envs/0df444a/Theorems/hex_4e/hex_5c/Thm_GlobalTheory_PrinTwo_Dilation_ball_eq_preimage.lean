-- Prove2me | Theorems.hex_4e.hex_5c.Thm_GlobalTheory_PrinTwo_Dilation_ball_eq_preimage
-- name    : GlobalTheory.PrinTwo.Dilation.ball_eq_preimage
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:56:09.684515+00:00
-- url     : https://prove2.me/theorems/4e5c6544-2dba-4575-8d29-9b61f8c6496c
-- title:
--   Dilation: ball eq preimage
-- statement:
--   The Dilation construction uses the ball eq preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DilationDifferenceMemSpan.lean#L64-L67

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

theorem GlobalTheory.PrinTwo.Dilation.ball_eq_preimage (c : k) (r : kˣ) : ball c r = (fun z => -c + z) ⁻¹' ball (0 : k) r := by sorry
