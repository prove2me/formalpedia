-- Prove2me | Theorems.hex_a9.hex_46.Thm_PI_TermsAtPtFiniteW_eq_of_trace_basis
-- name    : PI.TermsAtPtFiniteW.eq_of_trace_basis
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:59:52.286437+00:00
-- url     : https://prove2.me/theorems/a9461337-694b-48cb-8a43-0ca476a0c289
-- title:
--   Terms At Pt Finite W: eq of trace basis
-- statement:
--   The Terms At Pt Finite W construction uses the eq of trace basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/DShort.lean#L120-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/DShort.lean#L120-L137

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

theorem PI.TermsAtPtFiniteW.eq_of_trace_basis {E : Type} [Field E] [NumberField E] (a b : E)
    (h : ∀ k, Algebra.trace ℚ E (integralBasis E k * a) = Algebra.trace ℚ E (integralBasis E k * b)) :
    a = b := by sorry
