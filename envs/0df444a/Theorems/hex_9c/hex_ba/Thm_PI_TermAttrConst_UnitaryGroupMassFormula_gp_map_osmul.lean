-- Prove2me | Theorems.hex_9c.hex_ba.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gp_map_osmul
-- name    : PI.TermAttrConst.UnitaryGroupMassFormula.gp_map_osmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:26:25.767097+00:00
-- url     : https://prove2.me/theorems/9cba1245-2684-4793-bc79-ac0622a0f3d6
-- title:
--   Unitary Group Mass Formula: gp map osmul
-- statement:
--   The Unitary Group Mass Formula construction uses the gp map osmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GpLocPSubE.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/TermAttractorConstant/GpLocPSubE.lean#L22-L23

import Mathlib
import Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
import Definitions.hex_1d.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpLocPSubE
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
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ}

theorem PI.TermAttrConst.UnitaryGroupMassFormula.gp_map_osmul (n : S.V ≃ₗ[E] S.V) (o : 𝓞 E) (v : S.V) : n (o • v) = o • n v := by sorry
