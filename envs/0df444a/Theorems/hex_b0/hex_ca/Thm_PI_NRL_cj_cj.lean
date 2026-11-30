-- Prove2me | Theorems.hex_b0.hex_ca.Thm_PI_NRL_cj_cj
-- name    : PI.NRL.cj_cj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:28:18.853274+00:00
-- url     : https://prove2.me/theorems/b0caed7e-9486-5df4-9d48-f2deede69c27
-- title:
--   NRL: cj cj
-- statement:
--   The NRL construction uses the cj cj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/CoeCj.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/CoeCj.lean#L25-L26

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct
import Definitions.hex_d9.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_CoeCj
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
open PI PI.NRL
open NumberField IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem PI.NRL.cj_cj (x : 𝓞 E) : cj (cj x) = x := by sorry
