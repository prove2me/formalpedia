-- Prove2me | Theorems.hex_73.hex_ec.Thm_Formalism_L2_FormalSeriesBounds_RowTiePE0_endomorphism_limit_all
-- name    : Formalism.L2.FormalSeriesBounds.RowTiePE0.endomorphism_limit_all
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T23:11:51.993295+00:00
-- url     : https://prove2.me/theorems/73ec08ff-f653-5bc5-b390-553ab2373a88
-- title:
--   Row Tie PE0: endomorphism limit all
-- statement:
--   The Row Tie PE0 construction uses the endomorphism limit all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/EndomorphismLimitIntegral.lean#L128-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/EndomorphismLimitIntegral.lean#L128-L128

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

theorem Formalism.L2.FormalSeriesBounds.RowTiePE0.endomorphism_limit_all : EndomorphismLimitAll := by sorry
