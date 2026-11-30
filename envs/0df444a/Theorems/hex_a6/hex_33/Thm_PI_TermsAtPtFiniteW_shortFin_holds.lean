-- Prove2me | Theorems.hex_a6.hex_33.Thm_PI_TermsAtPtFiniteW_shortFin_holds
-- name    : PI.TermsAtPtFiniteW.shortFin_holds
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:51:40.13419+00:00
-- url     : https://prove2.me/theorems/a6331f03-216d-5709-89a1-190b97ea08a8
-- title:
--   Terms At Pt Finite W: short Fin holds
-- statement:
--   The Terms At Pt Finite W construction uses the short Fin holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/DShort.lean#L145-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermsFiniteAtPoint/DShort.lean#L145-L247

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

theorem PI.TermsAtPtFiniteW.shortFin_holds : ShortFin := by sorry
