-- Prove2me | Theorems.hex_6b.hex_78.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_C_mul
-- name    : Formalism.L2.FormalSeriesBounds.PartialDerivEval.intS_C_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T08:02:36.281814+00:00
-- url     : https://prove2.me/theorems/6b7801dd-28ed-4ba4-b3bf-ffe7f1e7995c
-- title:
--   Partial Deriv Eval: int S C mul
-- statement:
--   The Partial Deriv Eval construction uses the int S C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L97-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePGerm.lean#L97-L98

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
variable {C : Type} [Field C] {V : VF C} {τ : Type}

theorem Formalism.L2.FormalSeriesBounds.PartialDerivEval.intS_C_mul {c : C} (hc : V.Ge 0 c) {f : MvPowerSeries τ C} (hf : IntS V f) : IntS V (MvPowerSeries.C c * f) := by sorry
