-- Prove2me | Theorems.hex_79.hex_ec.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_lift_eval_zero
-- name    : Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.lift_eval_zero
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:44:54.527055+00:00
-- url     : https://prove2.me/theorems/79ece9c7-e48b-5782-84ed-8d9487c61645
-- title:
--   Lifted Coordinate Evaluation: lift eval zero
-- statement:
--   The Lifted Coordinate Evaluation construction uses the lift eval zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivDoubleMultiplicationJacobian.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivDoubleMultiplicationJacobian.lean#L33-L35

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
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
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation
open Formalism.L2.FormalSeriesBounds Formalism.L2.FormalSeriesBounds.PartialDerivEval Formalism.L2.FormalSeriesBounds.FirstUnitSeriesIntegrality Formalism.L2.FormalSeriesBounds.MulLFrob ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
  MvPowerSeries
variable {C : Type} [Field C] [CharZero C] {dd : ℕ}

theorem Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.lift_eval_zero (j : Fin dd) : ev ![(P0 : Pt C 2 dd)] ((0 : Pt C 1 dd) j) = 0 := by sorry
