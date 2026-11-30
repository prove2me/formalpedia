-- Prove2me | Theorems.hex_b5.hex_55.Thm_PI_BICNZ_itD_const_mul
-- name    : PI.BICNZ.itD_const_mul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:41:56.748438+00:00
-- url     : https://prove2.me/theorems/b555c43f-671b-599a-8902-c1526ec5d8a2
-- title:
--   BICNZ: it D const mul
-- statement:
--   The BICNZ construction uses the it D const mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanCoefficientNonzero/Factor.lean#L16-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ArchimedeanCoefficientNonzero/Factor.lean#L16-L22

import Definitions.hex_97.hex_54.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Development
import Definitions.hex_48.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanCoefficientNonzero_Factor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped InnerProductSpace ENNReal
noncomputable section
open PI PI.BICNZ
open Formalism.FourierDecayAlt.B Formalism.QuantumDeterminants Formalism.MainNotions.S.Pv.BetaCut

theorem PI.BICNZ.itD_const_mul (a : ℂ) (f : ℝ → ℂ) (n : ℕ) :
    iteratedDeriv n (fun y => a * f y) = fun y => a * iteratedDeriv n f y := by sorry
