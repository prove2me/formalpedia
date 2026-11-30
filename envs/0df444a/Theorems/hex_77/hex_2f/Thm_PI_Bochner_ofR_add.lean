-- Prove2me | Theorems.hex_77.hex_2f.Thm_PI_Bochner_ofR_add
-- name    : PI.Bochner.ofR_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:35:19.908016+00:00
-- url     : https://prove2.me/theorems/772f364c-ab19-43b1-bc28-c8cb0c6288b4
-- title:
--   Bochner: of R add
-- statement:
--   The Bochner construction uses the of R add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BochnerTheorem/RMKComplex.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BochnerTheorem/RMKComplex.lean#L16-L18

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

theorem PI.Bochner.ofR_add (g h : C(X, ℝ)) : ofR (g + h) = ofR g + ofR h := by sorry
