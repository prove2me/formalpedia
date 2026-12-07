-- Prove2me | Theorems.hex_8b.hex_d7.Thm_GlobalTheory_T_logCoordinateWedge_linearIndependent_span_eq_top
-- name    : GlobalTheory.T.logCoordinateWedge_linearIndependent_span_eq_top
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T21:13:39.421611+00:00
-- url     : https://prove2.me/theorems/8bd7dfd0-08c4-5f3b-b05d-bcb51b0b68cd
-- title:
--   T: log Coordinate Wedge linear Independent span eq top
-- statement:
--   The T construction uses the log Coordinate Wedge linear Independent span eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogCoordinateWedgeLinearIndependentSpanEqTopStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogCoordinateWedgeLinearIndependentSpanEqTopStatement.lean#L7-L8

import Mathlib
import Definitions.hex_90.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCoordinateWedgeLinearIndependentSpanEqTop
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_b1.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCoordinateWedgeLinearIndependentSpanEqTopStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.logCoordinateWedge_linearIndependent_span_eq_top : ∀ (K : Type) [Field K] (n : ℕ) (x : Fin n → Kˣ), IsCoord x → LinearIndependent K (logWedge x) ∧ Submodule.span K (Set.range (logWedge x)) = ⊤ := by sorry
