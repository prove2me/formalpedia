-- Prove2me | Theorems.hex_68.hex_1f.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_lift_eval_two_points
-- name    : Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.lift_eval_two_points
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:44:48.769512+00:00
-- url     : https://prove2.me/theorems/681ff0c4-7c85-59fc-bc74-5e07dc5b48a4
-- title:
--   Lifted Coordinate Evaluation: lift eval two points
-- statement:
--   The Lifted Coordinate Evaluation construction uses the lift eval two points property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivDoubleMultiplicationJacobian.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivDoubleMultiplicationJacobian.lean#L26-L28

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

theorem Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.lift_eval_two_points {m : ℕ} {a : Fin m → Pt C 1 dd} (ha : Z0 a) (f : PS C m dd) :
    ev ![(P0 : Pt C 2 dd)] (ev a f) = ev (fun k j => ev ![(P0 : Pt C 2 dd)] (a k j)) f := by sorry
