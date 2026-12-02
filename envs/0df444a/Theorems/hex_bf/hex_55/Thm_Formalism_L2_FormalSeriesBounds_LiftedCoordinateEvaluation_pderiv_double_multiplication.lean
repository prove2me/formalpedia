-- Prove2me | Theorems.hex_bf.hex_55.Thm_Formalism_L2_FormalSeriesBounds_LiftedCoordinateEvaluation_pderiv_double_multiplication
-- name    : Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.pderiv_double_multiplication
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:18:45.385705+00:00
-- url     : https://prove2.me/theorems/bf557eb3-336e-4b17-9fcd-c8d9bb937004
-- title:
--   Lifted Coordinate Evaluation: pderiv double multiplication
-- statement:
--   The Lifted Coordinate Evaluation construction uses the pderiv double multiplication property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivDoubleMultiplicationJacobian.lean#L260-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CharacterGerms/PderivDoubleMultiplicationJacobian.lean#L260-L268

import Definitions.hex_80.hex_6a.Def_Formalism_LocalToGlobal_CharacterGerms_GermEvalOneStandardPointSelf
import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_e4.hex_e3.Def_Formalism_LocalToGlobal_CharacterGerms_PderivDoubleMultiplicationJacobian
import Theorems.hex_a2.hex_69.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_pderiv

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

theorem Formalism.L2.FormalSeriesBounds.LiftedCoordinateEvaluation.pderiv_double_multiplication (Y : FBChart C V O dd) (n : ℕ) (k i : Fin dd) :
    pderiv C ((0 : Fin 2), i) (mm2 Y.B.G n k) = (n : PS C 2 dd) * ∑ m, evl Y n (J2 Y.B.G k m) * logJacobianTwoPoints Y m i := by sorry
