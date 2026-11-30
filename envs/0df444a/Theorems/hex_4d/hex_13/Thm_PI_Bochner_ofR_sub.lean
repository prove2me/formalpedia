-- Prove2me | Theorems.hex_4d.hex_13.Thm_PI_Bochner_ofR_sub
-- name    : PI.Bochner.ofR_sub
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:35:22.80075+00:00
-- url     : https://prove2.me/theorems/4d1363db-346d-575a-85b6-f8160d53aa76
-- title:
--   Bochner: of R sub
-- statement:
--   The Bochner construction uses the of R sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BochnerTheorem/RMKComplex.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BochnerTheorem/RMKComplex.lean#L20-L22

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

theorem PI.Bochner.ofR_sub (g h : C(X, ℝ)) : ofR (g - h) = ofR g - ofR h := by sorry
