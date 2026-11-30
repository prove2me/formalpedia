-- Prove2me | Theorems.hex_80.hex_c1.Thm_PI_Bochner_ofR_smul
-- name    : PI.Bochner.ofR_smul
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:35:21.328229+00:00
-- url     : https://prove2.me/theorems/80c1a59f-868d-4818-8185-0b4feb95636c
-- title:
--   Bochner: of R smul
-- statement:
--   The Bochner construction uses the of R smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BochnerTheorem/RMKComplex.lean#L24-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/BochnerTheorem/RMKComplex.lean#L24-L26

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

theorem PI.Bochner.ofR_smul (c : ℝ) (g : C(X, ℝ)) : ofR (c • g) = (c : ℂ) • ofR g := by sorry
