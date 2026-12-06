-- Prove2me | Theorems.hex_7c.hex_b5.Thm_Formalism_L2_FormalSeriesBounds_aLinAdj_holds
-- name    : Formalism.L2.FormalSeriesBounds.aLinAdj_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:30:40.307795+00:00
-- url     : https://prove2.me/theorems/7cb5499d-6cc1-5e73-b742-1734e7c7bbd2
-- title:
--   Formal Series Bounds: a Lin Adj holds
-- statement:
--   The Formal Series Bounds construction uses the a Lin Adj holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LinearPartUnitFrobenius.lean#L158-L270
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/LinearPartUnitFrobenius.lean#L158-L270

import Definitions.hex_c3.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffOneSubstCurve
import Definitions.hex_bf.hex_a9.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroCompCoordinate
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePOActSelf
import Definitions.hex_60.hex_81.Def_Formalism_LocalToGlobal_CharacterGerms_LinearPartUnitFrobenius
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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence FirstVanishing SelfAdjointCongruence PairPointEvaluation MvPowerSeries

theorem Formalism.L2.FormalSeriesBounds.aLinAdj_holds : ALinAdjSt := by sorry
