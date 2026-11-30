-- Prove2me | Theorems.hex_a7.hex_94.Thm_Kyprianou_Ch06_WorkerA_bertZeroDriftLevyMarginalUpperBound
-- name    : Kyprianou.Ch06.WorkerA.bertZeroDriftLevyMarginalUpperBound
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T14:27:21.68895+00:00
-- url     : https://prove2.me/theorems/a794a805-6eb5-561f-ad85-2b22a3a8b2f0
-- title:
--   Zero physical drift bounded variation Lévy marginal exponential upper bound
-- statement:
--   A bounded variation zero physical drift Lévy marginal has an exponential upper bound from its signed capped moments when the negative capped moments are strictly positive.
-- source:
--   Maller (2018), specialised sufficiency argument.

import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerA.bertZeroDriftLevyMarginalUpperBound {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (b : Real) (sigma2 : NNReal) (nu : Measure Real)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 nu)
    (hBV : sigma2 = 0 ∧ (∫⁻ x in Ioo (-1 : Real) 1, ENNReal.ofReal |x| ∂nu) < ⊤)
    (hDrift : b - ∫ x in Ioo (-1 : Real) 1, x ∂nu = 0)
    (t : NNReal)
    (hneg : 0 < ((nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)) (Ioi 0))
    (hcapPos : ∀ x > 0, 0 < (∫⁻ u in Ioi (0 : Real), ENNReal.ofReal (min x u)
      ∂((nu.restrict (Iio (0 : Real))).map (fun z : Real => -z)))) :
    let U := nu.restrict (Ioi (0 : Real))
    let V := (nu.restrict (Iio (0 : Real))).map (fun x : Real => -x)
    let A (mu : Measure Real) (x : Real) := (∫⁻ u in Ioi (0 : Real),
      ENNReal.ofReal (min x u) ∂mu).toReal
    let B (x : Real) := ((1-Real.exp (-1))*A V x/2 - (Real.exp 1-1)*A U x)/x
    P {w | 0 < X t w} ≤ ENNReal.ofReal (t : Real) *
      ∫⁻ x in Ioi (0 : Real), ENNReal.ofReal (Real.exp 1 * Real.exp (-B x*(t : Real))) ∂U := by
  sorry
