-- Prove2me | Theorems.hex_61.hex_3a.Thm_GlobalTheory_LogDR_dlogBasis_apply
-- name    : GlobalTheory.LogDR.dlogBasis_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-05T20:05:40.415567+00:00
-- url     : https://prove2.me/theorems/613a7f93-de50-59b5-a03f-5e05e59946a2
-- title:
--   Log DR: dlog Basis apply
-- statement:
--   The Log DR construction uses the dlog Basis apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogCoordinateWedgeLinearIndependentSpanEqTop.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LogCoordinateWedgeLinearIndependentSpanEqTop.lean#L18-L21

import Mathlib
import Definitions.hex_a1.hex_e6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEulerContraction
import Definitions.hex_90.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogCoordinateWedgeLinearIndependentSpanEqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LogDR
open GlobalTheory GlobalTheory.LogDR

theorem GlobalTheory.LogDR.dlogBasis_apply {K : Type} [Field K] {n : ℕ} (x : Fin n → Kˣ) (hx : IsCoord x) (i : Fin n) :
    dlogBasis x hx i = dlog (x i) := by sorry
