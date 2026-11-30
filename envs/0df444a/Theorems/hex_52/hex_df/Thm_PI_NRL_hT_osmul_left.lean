-- Prove2me | Theorems.hex_52.hex_df.Thm_PI_NRL_hT_osmul_left
-- name    : PI.NRL.hT_osmul_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:45:39.41913+00:00
-- url     : https://prove2.me/theorems/52df1385-afd2-50ca-bf97-304269332c03
-- title:
--   NRL: h T osmul left
-- statement:
--   The NRL construction uses the h T osmul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/HTOsmulRight.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/NormRepresentationLift/HTOsmulRight.lean#L16-L17

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct
import Definitions.hex_d9.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_CoeCj
import Definitions.hex_d0.hex_ab.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_HTOsmulRight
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
open NumberField IsDedekindDomain Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.NRL.hT_osmul_left (a : 𝓞 E) (y w : S.V) : S.hT (a • y) w = star (a : E) * S.hT y w := by sorry
