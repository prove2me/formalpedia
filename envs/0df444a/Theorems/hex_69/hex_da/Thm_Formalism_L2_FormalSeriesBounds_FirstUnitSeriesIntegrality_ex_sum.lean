-- Prove2me | Theorems.hex_69.hex_da.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ex_sum
-- name    : Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.ex_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:13:30.746754+00:00
-- url     : https://prove2.me/theorems/69da3861-b435-5765-b4fa-16eff7858b93
-- title:
--   First Unit Series Integrality: ex sum
-- statement:
--   The First Unit Series Integrality construction uses the ex sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L63-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L63-L73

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

theorem Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.ex_sum {σ ι : Type} (s : Finset ι) (f : ι → MvPowerSeries σ C) (hf : ∀ i, constantCoeff (f i) = 0) :
    ex (∑ i ∈ s, f i) = ∏ i ∈ s, ex (f i) := by sorry
