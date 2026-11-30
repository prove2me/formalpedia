-- Prove2me | Theorems.hex_d5.hex_d4.Thm_PI_EF_Rect_rectInt_eq_zero_of_differentiableOn
-- name    : PI.EF.Rect.rectInt_eq_zero_of_differentiableOn
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T13:44:55.958553+00:00
-- url     : https://prove2.me/theorems/d5d4e03e-b169-47b1-a88a-fbc03c9811de
-- title:
--   Rect: rect Int eq zero of differentiable On
-- statement:
--   The Rect construction uses the rect Int eq zero of differentiable On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ExplicitFormula/RectIntEqZeroOfDifferentiableOn.lean#L252-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ExplicitFormula/RectIntEqZeroOfDifferentiableOn.lean#L252-L258

import Mathlib
import Definitions.hex_2f.hex_61.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ExplicitFormula_RectIntEqZeroOfDifferentiableOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.EF PI.EF.Rect
open Complex MeasureTheory intervalIntegral Set Filter Topology Real

theorem PI.EF.Rect.rectInt_eq_zero_of_differentiableOn {f : ℂ → ℂ} {z w : ℂ} (hre : z.re ≤ w.re)
    (him : z.im ≤ w.im) (hf : DifferentiableOn ℂ f (rectClosed z w)) : rectInt f z w = 0 := by sorry
