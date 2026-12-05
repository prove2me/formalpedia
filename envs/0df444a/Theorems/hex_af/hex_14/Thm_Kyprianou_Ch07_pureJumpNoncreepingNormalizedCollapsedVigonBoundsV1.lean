-- Prove2me | Theorems.hex_af.hex_14.Thm_Kyprianou_Ch07_pureJumpNoncreepingNormalizedCollapsedVigonBoundsV1
-- name    : Kyprianou.Ch07.pureJumpNoncreepingNormalizedCollapsedVigonBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T08:41:06.950604+00:00
-- url     : https://prove2.me/theorems/af14ab7a-c64c-541b-ab5d-1a1226933218
-- title:
--   Kyprianou.Ch07.pureJumpNoncreepingNormalizedCollapsedVigonBoundsV1
-- statement:
--   Automatically extracted helper theorem Kyprianou.Ch07.pureJumpNoncreepingNormalizedCollapsedVigonBoundsV1 from oversized parent candidate 5db68f0f4134abb9a52e466a08337fa9a3c2d0804a9985397216cb7396f9b2f7.
-- source:
--   candidate-decomposition:03d82d0e-e83b-52d1-a25b-514b63a28390:5db68f0f4134abb9a52e466a08337fa9a3c2d0804a9985397216cb7396f9b2f7

import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_d8.hex_4e.Def_Kyprianou_Ch06_LevyKhintchineTriple
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch07.pureJumpNoncreepingNormalizedCollapsedVigonBoundsV1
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
    (hPositive : (∫⁻ t : ℝ in Ioc 0 1, ENNReal.ofReal t ∂Pi) = ⊤)
    (hNoCreep : ¬ (0 < Kyprianou.Ch05.creepingProbability P X (fun _ => (⊤ : WithTop NNReal)) 1)) :
    ∃ (c C K : NNReal), 0 < c ∧ 0 < C ∧ ∀ e : ℝ, 0 < e → e ≤ 1 →
      ∃ (PiNeg : Measure ℝ) (Aplus Aminus : ℝ → ℝ),
      Measurable Aminus ∧ 0 < Aplus 1 ∧
      (∀ z : ℝ, z ∈ Ioc 0 1 → 0 < Aplus z ∧ Aplus z ≤ Aplus 1) ∧
      (∀ t : ℝ, t ∈ Ioc 0 e → 0 < Aminus t) ∧
      (∀ t : ℝ, t ∈ Ioc 0 e →
        (c : ENNReal) * (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z / Aplus z) ∂PiNeg)
          ≤ ENNReal.ofReal (Aminus t)) ∧
      (∀ t : ℝ, t ∈ Ioc 0 e →
        (∫⁻ z : ℝ in Ico (-1) 0, ENNReal.ofReal ((-z) * min (-z) t) ∂Pi) ≤
          (∫⁻ z : ℝ in Ioc 0 1, ENNReal.ofReal (z * min t z) ∂PiNeg)) ∧
      ENNReal.ofReal (Aplus 1) ≤ (C : ENNReal) *
        ((∫⁻ t : ℝ in Ioc 0 e, ENNReal.ofReal (t^2 / Aminus t) ∂Pi) +
          ENNReal.ofReal e * ((∫⁻ t : ℝ in Ioc e 1, ENNReal.ofReal t ∂Pi) + (K : ENNReal)) / ENNReal.ofReal (Aminus e)) := by sorry
