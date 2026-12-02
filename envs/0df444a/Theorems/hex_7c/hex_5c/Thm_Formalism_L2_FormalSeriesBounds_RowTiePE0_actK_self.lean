-- Prove2me | Theorems.hex_7c.hex_5c.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_actK_self
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePE0.actK_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:03:49.110256+00:00
-- url     : https://prove2.me/theorems/7c5ccfa2-60af-53ae-800c-670d3b771f2e
-- title:
--   Row Tie PE0: act K self
-- statement:
--   The Row Tie PE0 construction uses the act K self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/EndomorphismLimitIntegral.lean#L16-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/EndomorphismLimitIntegral.lean#L16-L17

import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Definitions.hex_51.hex_36.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieProj
import Definitions.hex_b8.hex_2e.Def_Formalism_LocalToGlobal_CharacterGerms_EndomorphismLimitIntegral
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
open Formalism.L2.FormalSeriesBounds.RowTiePE0
open PartialDerivEval
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.RowTiePE0.actK_self (B : FB C dd O) (a : O) : B.actK C a = B.A.act a := by sorry
