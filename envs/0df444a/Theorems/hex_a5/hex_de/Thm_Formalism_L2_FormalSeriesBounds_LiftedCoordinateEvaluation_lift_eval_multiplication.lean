-- Prove2me | Theorems.hex_a5.hex_de.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_lift_eval_multiplication
-- name    : Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.lift_eval_multiplication
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:29:27.909979+00:00
-- url     : https://prove2.me/theorems/a5de3d12-122e-498d-8146-d3ad230945fe
-- title:
--   Lifted Coordinate Evaluation: lift eval multiplication
-- statement:
--   The Lifted Coordinate Evaluation construction uses the lift eval multiplication property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivDoubleMultiplicationJacobian.lean#L229-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivDoubleMultiplicationJacobian.lean#L229-L235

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
variable {V : VF C} {O : Type} [CommRing O] [StarRing O]

theorem Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.lift_eval_multiplication (Y : FBChart C V O dd) (n : ℕ) (f : PS C 1 dd) :
    ev ![(P0 : Pt C 2 dd)] (ev ![mulL Y.B.G.F n] f) = ev ![mm2 Y.B.G n] f := by sorry
