-- Prove2me | Theorems.hex_c5.hex_d8.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_constant_zero_first_two_points
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.constant_zero_first_two_points
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:04:18.48619+00:00
-- url     : https://prove2.me/theorems/c5d8735b-9e0b-41bd-9dc2-7e465be07144
-- title:
--   Partial Deriv Eval: constant zero first two points
-- statement:
--   The Partial Deriv Eval construction uses the constant zero first two points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L175-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L175-L176

import Definitions.hex_42.hex_8b.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieFB
import Definitions.hex_9b.hex_89.Def_Formalism_FormalGroupLog_FormalGroupLogProofs_ChainRule
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.constant_zero_first_two_points : Z0 (![pt C dd 0, pt C dd 1, 0] : Fin 3 → Pt C 2 dd) := by sorry
