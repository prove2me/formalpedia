-- Prove2me | Theorems.hex_4f.hex_8a.Thm_Kyprianou_Ch07_pureJumpUBVFrullaniCreepingSlopeV1
-- name    : Kyprianou.Ch07.pureJumpUBVFrullaniCreepingSlopeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T12:43:11.43332+00:00
-- url     : https://prove2.me/theorems/4f8a6b0f-f510-57fe-ab57-148256b53848
-- title:
--   Kyprianou.Ch07.pureJumpUBVFrullaniCreepingSlopeV1
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.pureJumpUBVFrullaniCreepingSlopeV1 from oversized parent candidate 8e9972d8cdfb62346392a8ec6533ec92a84227927be2b192710e7da136bff64a.
-- source:
--   candidate-decomposition:9caa8425-fb7b-5b6d-9960-a9ea15457664:8e9972d8cdfb62346392a8ec6533ec92a84227927be2b192710e7da136bff64a

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.pureJumpUBVFrullaniCreepingSlopeV1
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
    let g := (fun q t : ℝ => ∫ w, (if 0 < X t.toNNReal w then 1 - Real.exp (-q * X t.toNNReal w) else 0) ∂P)
    ∃ d : ℝ, 0 ≤ d ∧
      (∀ q : ℝ, 0 < q → IntegrableOn (fun t : ℝ => Real.exp (-t) * g q t / t) (Ioi 0)) ∧
      Tendsto (fun q : ℝ => Real.exp (∫ t in Ioi (0:ℝ), Real.exp (-t) * g q t / t) / q) atTop (𝓝 d) ∧
      ((0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1) ↔ 0 < d) := by sorry
