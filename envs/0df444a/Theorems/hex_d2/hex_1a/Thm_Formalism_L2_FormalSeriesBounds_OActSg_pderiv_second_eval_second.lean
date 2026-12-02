-- Prove2me | Theorems.hex_d2.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_OActSg_pderiv_second_eval_second
-- name    : Formalism.L2.FormalSeriesBounds.OActSg.pderiv_second_eval_second
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-02T18:04:09.716636+00:00
-- url     : https://prove2.me/theorems/d21a8aac-2aca-51f2-9c03-7a9935191e2e
-- title:
--   OAct Sg: pderiv second eval second
-- statement:
--   The OAct Sg construction uses the pderiv second eval second property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOActSg.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/RowTiePOActSg.lean#L23-L25

import Definitions.hex_2e.hex_82.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActLog
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_77.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSg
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
open Formalism.L2.FormalSeriesBounds.OActSg
open PartialDerivEval LogEx OActLog
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.OActSg.pderiv_second_eval_second (f : PS C 1 dd) (i : Fin dd) :
    pderiv C ((1 : Fin 2), i) (ev (n := 2) ![pt C dd 1] f) = ev (n := 2) ![pt C dd 1] (pderiv C ((0 : Fin 1), i) f) := by sorry
