-- Prove2me | Theorems.hex_77.hex_fc.Thm_Kyprianou_Ch07_upwardCreepingTripletPureJumpUBVCriterionV2
-- name    : Kyprianou.Ch07.upwardCreepingTripletPureJumpUBVCriterionV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T05:45:37.500485+00:00
-- url     : https://prove2.me/theorems/77fccd88-3c17-5283-af23-d61b10695f5b
-- title:
--   Doney–Vigon upward creeping criterion for pure-jump unbounded variation
-- statement:
--   Let X be a non-compound-Poisson real Lévy process with Lévy–Khintchine triplet (b, σ², Π). Suppose σ²=0 and ∫_{|x|<1}|x| Π(dx)=∞. Its first strict upward passage above level 1 has zero overshoot with positive probability if and only if ∫_{(0,1]} t²/B(t) Π(dt)<∞, where B(t)=∫_{[-1,0)} (−z) min(−z,t) Π(dz). The quotient is in the extended nonnegative reals, so positive t² divided by zero is infinite.
-- source:
--   Doney (2007), Fluctuation Theory for Lévy Processes, §6.4, Theorem 20 (Vigon).

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

namespace Kyprianou.Ch07

/-- The zero-Gaussian unbounded-variation case of the corrected criterion. -/
theorem upwardCreepingTripletPureJumpUBVCriterionV2
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hGaussianZero : sigma2 = 0)
    (hUnboundedVariation : ¬ ((∫⁻ x : ℝ in {x | |x| < 1},
      ENNReal.ofReal |x| ∂Pi) < ⊤)) :
    0 < Kyprianou.Ch05.creepingProbability
      P X (fun _ => (⊤ : WithTop NNReal)) 1 ↔
      (∫⁻ t : Real in Set.Ioc 0 1,
         ENNReal.ofReal (t^2) /
         (∫⁻ z : Real in Set.Ico (-1) 0,
            ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ∂Pi) < ⊤ := by
  sorry

end Kyprianou.Ch07
