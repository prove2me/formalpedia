-- Prove2me | Theorems.hex_5e.hex_d6.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_first_partial_unit_eq_exp
-- name    : Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.first_partial_unit_eq_exp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T17:13:25.699405+00:00
-- url     : https://prove2.me/theorems/5ed6622b-b606-5684-95df-3a17a8b9a82b
-- title:
--   First Unit Series Integrality: first partial unit eq exp
-- statement:
--   The First Unit Series Integrality construction uses the first partial unit eq exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L193-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L193-L251

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ MvPowerSeries
variable {C : Type} [Field C] [CharZero C]
variable {dd : ℕ}
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]

theorem Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.first_partial_unit_eq_exp (Y : FBChart C V O dd) (n : ℕ) : p1 Y n = ex (gg Y n + Y.h - gg Y (n + 1)) := by sorry
