-- Prove2me | Theorems.hex_af.hex_06.Thm_Formalism_L2_FormalSeriesBounds_FirstUnitSeriesIntegrality_ev_ex
-- name    : Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.ev_ex
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T08:30:52.655498+00:00
-- url     : https://prove2.me/theorems/af0644e2-a280-5b5a-b1b9-3aa7defd7271
-- title:
--   First Unit Series Integrality: ev ex
-- statement:
--   The First Unit Series Integrality construction uses the ev ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L75-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/ConstantZeroDoubleMultiplicationPair.lean#L75-L78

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

theorem Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality.ev_ex {m n dd : ℕ} {a : Fin m → Pt C n dd} (ha : Z0 a) (f : PS C m dd) (hf : constantCoeff f = 0) :
    ev a (ex f) = ex (ev a f) := by sorry
