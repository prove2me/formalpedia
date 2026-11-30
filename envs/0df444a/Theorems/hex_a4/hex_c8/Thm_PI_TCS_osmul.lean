-- Prove2me | Theorems.hex_a4.hex_c8.Thm_PI_TCS_osmul
-- name    : PI.TCS.osmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T06:03:55.660065+00:00
-- url     : https://prove2.me/theorems/a4c8ee25-3db0-4509-9dcb-0c2b8fc42647
-- title:
--   TCS: osmul
-- statement:
--   The TCS construction uses the osmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/FrameMemLocP.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermCarrierStability/FrameMemLocP.lean#L16-L17

import Mathlib
import Definitions.hex_51.hex_60.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermDef
import Definitions.hex_49.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermCarrierStability_FrameMemLocP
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
open PI PI.TCS
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.TCS.osmul (o : 𝓞 E) (v : S.V) : o • v = (o : E) • v := by sorry
