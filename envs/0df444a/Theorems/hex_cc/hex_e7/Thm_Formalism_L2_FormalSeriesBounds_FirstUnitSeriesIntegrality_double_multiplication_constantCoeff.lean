-- Prove2me | Theorems.hex_cc.hex_e7.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_double_multiplication_constantCoeff
-- name    : Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.double_multiplication_constantCoeff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T08:49:26.480327+00:00
-- url     : https://prove2.me/theorems/cce775f7-5946-496e-8c20-c795932c4e96
-- title:
--   First Unit Series Integrality: double multiplication constant Coeff
-- statement:
--   The First Unit Series Integrality construction uses the double multiplication constant Coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L141-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L141-L142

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

theorem Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.double_multiplication_constantCoeff (G : FGLaw C dd) (n : ℕ) (i : Fin dd) : constantCoeff (mm2 G n i) = 0 := by sorry
