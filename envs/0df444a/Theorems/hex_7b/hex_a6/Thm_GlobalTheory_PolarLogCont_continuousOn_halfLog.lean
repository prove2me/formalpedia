-- Prove2me | Theorems.hex_7b.hex_a6.Thm_GlobalTheory_PolarLogCont_continuousOn_halfLog
-- name    : GlobalTheory.PolarLogCont.continuousOn_halfLog
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T14:11:06.595902+00:00
-- url     : https://prove2.me/theorems/7ba6f7a5-f538-5a27-990c-75515fd0e1ef
-- title:
--   Polar Log Cont: continuous On half Log
-- statement:
--   The Polar Log Cont construction uses the continuous On half Log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsContinuousOnPolarLog.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsContinuousOnPolarLog.lean#L16-L25

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_2d.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsContinuousOnPolarLog
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.PolarLogCont
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.PolarLogCont.continuousOn_halfLog : ContinuousOn (halfLog (n := n)) {g | IsUnit g} := by sorry
