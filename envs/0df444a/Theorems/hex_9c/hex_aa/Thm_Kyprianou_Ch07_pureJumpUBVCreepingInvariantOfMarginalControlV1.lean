-- Prove2me | Theorems.hex_9c.hex_aa.Thm_Kyprianou_Ch07_pureJumpUBVCreepingInvariantOfMarginalControlV1
-- name    : Kyprianou.Ch07.pureJumpUBVCreepingInvariantOfMarginalControlV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T12:19:33.486006+00:00
-- url     : https://prove2.me/theorems/9caa8425-fb7b-5b6d-9960-a9ea15457664
-- title:
--   Kyprianou.Ch07.pureJumpUBVCreepingInvariantOfMarginalControlV1
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.pureJumpUBVCreepingInvariantOfMarginalControlV1 from oversized parent candidate 5df0421b50255a5443e40d4e8509e70c5781216174351c70534163e3a719c9a2.
-- source:
--   candidate-decomposition:3b0eded5-6f19-520e-8f2e-77a5297ac504:5df0421b50255a5443e40d4e8509e70c5781216174351c70534163e3a719c9a2

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Dirac
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.pureJumpUBVCreepingInvariantOfMarginalControlV1
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (b : Real) (sigma2 : NNReal) (Pi : Measure Real)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hNonCompound : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess P X)
    (hTriplet : Kyprianou.Ch06.IsLevyKhintchineTriplet P X b sigma2 Pi)
    (hGaussianZero : sigma2 = 0)
    (hUnboundedVariation : ¬ ((∫⁻ x : ℝ in {x | |x| < 1},
      ENNReal.ofReal |x| ∂Pi) < ⊤))
    {Omega' : Type} [MeasurableSpace Omega']
    (Q : Measure Omega') [IsProbabilityMeasure Q]
    (Y : NNReal → Omega' → ℝ) (b' : ℝ) (Pi' : Measure ℝ)
    (hY : Kyprianou.Ch06.IsRealLevyProcess Q Y)
    (hNCY : ¬ Kyprianou.Ch06.IsCompoundPoissonProcess Q Y)
    (hTY : Kyprianou.Ch06.IsLevyKhintchineTriplet Q Y b' 0 Pi')
    (hUVY : ¬ ((∫⁻ x : ℝ in {x | |x| < 1}, ENNReal.ofReal |x| ∂Pi') < ⊤))
    (R : NNReal) (hClose : ∀ (q t : ℝ), 0 ≤ q → 0 < t →
        |(∫ w, (if 0 < X t.toNNReal w then 1 - Real.exp (-q * X t.toNNReal w) else 0) ∂P) -
         (∫ w, (if 0 < Y t.toNNReal w then 1 - Real.exp (-q * Y t.toNNReal w) else 0) ∂Q)| ≤ (R : ℝ) * t) :
    (0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1) ↔ (0 < Kyprianou.Ch05.creepingProbability Q Y (fun _ => (⊤ : WithTop NNReal)) 1) := by sorry
