-- Prove2me | Theorems.hex_5d.hex_bc.Thm_PI_TermsAtPtFiniteW_trace_int_of_isIntegral
-- name    : PI.TermsAtPtFiniteW.trace_int_of_isIntegral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:52:01.428321+00:00
-- url     : https://prove2.me/theorems/5dbc37b7-ff6d-524c-94a8-743ed5b7b3a3
-- title:
--   Terms At Pt Finite W: trace int of is Integral
-- statement:
--   The Terms At Pt Finite W construction uses the trace int of is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/DShort.lean#L139-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/DShort.lean#L139-L143

import Mathlib
import Definitions.hex_e5.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_CarrierRow
import Definitions.hex_f7.hex_08.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermsFiniteAtPoint_DShort
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermsAtPtFiniteW
open NumberField Formalism.BasicNotions

theorem PI.TermsAtPtFiniteW.trace_int_of_isIntegral {E : Type} [Field E] [NumberField E] (z : E) (hz : IsIntegral ℤ z) :
    ∃ n : ℤ, (n : ℚ) = Algebra.trace ℚ E z := by sorry
