-- Prove2me | Theorems.hex_d9.hex_7b.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_subst_ex
-- name    : Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.subst_ex
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:44:46.678615+00:00
-- url     : https://prove2.me/theorems/d97bb823-d510-57bd-bf3d-a6c1707bb264
-- title:
--   First Unit Series Integrality: subst ex
-- statement:
--   The First Unit Series Integrality construction uses the subst ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L38-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L38-L45

import Definitions.hex_5b.hex_9c.Def_Formalism_LocalToGlobal_CharacterGerms_RankMaximalOfNondegenerateOfUnitSeriesIntegral
import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_b5.hex_ae.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroDoubleMultiplicationPair
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst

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

theorem Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.subst_ex {σ τ : Type} [Finite σ] (h : σ → MvPowerSeries τ C)
    (hh : ∀ i, constantCoeff (h i) = 0) (f : MvPowerSeries σ C) (hf : constantCoeff f = 0) :
    subst h (ex f) = ex (subst h f) := by sorry
