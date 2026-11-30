-- Prove2me | Theorems.hex_89.hex_8a.Thm_GlobalTheory_linear_sub_log_lower_bound_shifted
-- name    : GlobalTheory.linear_sub_log_lower_bound_shifted
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:39:12.974937+00:00
-- url     : https://prove2.me/theorems/898a7690-03e8-4774-b570-b0df59e9a7b5
-- title:
--   Global Theory: linear sub log lower bound shifted
-- statement:
--   The Global Theory construction uses the linear sub log lower bound shifted property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearSubLogLowerBoundShifted.lean#L7-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LinearSubLogLowerBoundShifted.lean#L7-L27

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_13.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearSubLogLowerBoundShifted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory

theorem GlobalTheory.linear_sub_log_lower_bound_shifted :
    ∀ C s x : ℝ, 1 ≤ C → 0 < s → s ≤ 1 → -2 - C < x →
      -(C + 2) * Real.log ((C + 2) / s) - (C + 2) ≤ s * x - C * Real.log (2 + C + x) := by sorry
