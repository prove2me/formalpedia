-- Prove2me | Theorems.hex_d3.hex_5f.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_pderiv_last_eval_first_two
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.pderiv_last_eval_first_two
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T08:12:54.151655+00:00
-- url     : https://prove2.me/theorems/d35f7b36-0247-4982-b7ff-0f50a768b5cd
-- title:
--   Partial Deriv Eval: pderiv last eval first two
-- statement:
--   The Partial Deriv Eval construction uses the pderiv last eval first two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L239-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L239-L245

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

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.pderiv_last_eval_first_two (i : Fin dd) (f : PS C 2 dd) : pderiv C ((2 : Fin 3), i) (ev (n := 3) ![pt C dd 0, pt C dd 1] f) = 0 := by sorry
