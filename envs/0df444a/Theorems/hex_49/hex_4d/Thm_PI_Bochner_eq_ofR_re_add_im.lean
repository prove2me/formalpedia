-- Prove2me | Theorems.hex_49.hex_4d.Thm_PI_Bochner_eq_ofR_re_add_im
-- name    : PI.Bochner.eq_ofR_re_add_im
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:35:21.27256+00:00
-- url     : https://prove2.me/theorems/494d65a5-ae7c-5756-aa7a-ac4d5575fd43
-- title:
--   Bochner: eq of R re add im
-- statement:
--   The Bochner construction uses the eq of R re add im property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BochnerTheorem/RMKComplex.lean#L32-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BochnerTheorem/RMKComplex.lean#L32-L34

import Mathlib
import Definitions.hex_f1.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BochnerTheorem_StepGelfand
import Definitions.hex_1f.hex_d2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_BochnerTheorem_RMKComplex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ComplexConjugate ComplexOrder CompactlySupported
open PI PI.Bochner
variable {X : Type*} [TopologicalSpace X]

theorem PI.Bochner.eq_ofR_re_add_im (f : C(X, ℂ)) : f = ofR (reC f) + Complex.I • ofR (imC f) := by sorry
