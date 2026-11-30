-- Prove2me | Theorems.hex_7c.hex_5b.Thm_PI_TermsAtPtFiniteW_exists_common_den
-- name    : PI.TermsAtPtFiniteW.exists_common_den
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:52:00.293619+00:00
-- url     : https://prove2.me/theorems/7c5b023f-951e-5ac4-aec5-63d7dd39d202
-- title:
--   Terms At Pt Finite W: exists common den
-- statement:
--   The Terms At Pt Finite W construction uses the exists common den property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/DShort.lean#L66-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/DShort.lean#L66-L118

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

theorem PI.TermsAtPtFiniteW.exists_common_den {E : Type} [Field E] [NumberField E] (t : Finset E) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ e ∈ t, IsIntegral ℤ ((d : E) * e) := by sorry
