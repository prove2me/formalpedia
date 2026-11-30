-- Prove2me | Theorems.hex_9c.hex_8b.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_intS_of_mul_eq_one
-- name    : Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.intS_of_mul_eq_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:44:45.695425+00:00
-- url     : https://prove2.me/theorems/9c8b6347-510b-59f6-91c7-06df1c47f3ef
-- title:
--   First Unit Series Integrality: int S of mul eq one
-- statement:
--   The First Unit Series Integrality construction uses the int S of mul eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L80-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L80-L107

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

theorem Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.intS_of_mul_eq_one {σ : Type} {V : VF C} {u v : MvPowerSeries σ C} (huv : u * v = 1)
    (hu0 : constantCoeff u = 1) (hu : IntS V u) : IntS V v := by sorry
