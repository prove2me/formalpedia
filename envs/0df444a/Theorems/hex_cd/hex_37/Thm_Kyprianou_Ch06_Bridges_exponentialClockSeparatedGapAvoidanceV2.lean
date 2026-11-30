-- Prove2me | Theorems.hex_cd.hex_37.Thm_Kyprianou_Ch06_Bridges_exponentialClockSeparatedGapAvoidanceV2
-- name    : Kyprianou.Ch06.Bridges.exponentialClockSeparatedGapAvoidanceV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T22:40:10.264205+00:00
-- url     : https://prove2.me/theorems/cd378573-5c8f-59cc-98b4-afb4ec338fe7
-- title:
--   Exponential-clock separated gap avoids the independent random level
-- statement:
--   For a fixed raw-history functional at a and measurable fresh-path reward at the residual exponential time, almost every positive gap r has zero probability that the clock survives a+r and the increment over the gap equals the past functional minus the fresh-path reward. Use the independent four-coordinate product law, exponential memorylessness, and the fixed-level almost-everywhere atomlessness theorem with the independent random level.
-- source:
--   Kyprianou (2006), Theorem 6.16

import Mathlib
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory ProbabilityTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.exponentialClockSeparatedGapAvoidanceV2 {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (hX : IsRealLevyProcess P X)
    (Y : Real → Omega → Real)
    (hY : Measurable (fun z : Real × Omega => Y z.1 z.2))
    (hYX : ∀ r : Real, Y r =ᵐ[P] X r.toNNReal)
    (hAtom : ∀ x : Real, ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))),
      P {w | Y r w = x} = 0)
    (a : NNReal)
    (H : (NNReal → Real) → Real) (hH : Measurable H)
    (hRaw : Measurable[PerfCorrMSQ.natFiltr X a] (fun w => H (fun u => X u w)))
    (G : (NNReal → Real) × Real → Real) (hG : Measurable G)
    (e : Omega → NNReal) (he : Measurable e) (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p*(t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    ∀ᵐ r ∂(volume.restrict (Ioi (0 : Real))),
      let b := a+r.toNNReal
      P {w | b ≤ e w ∧
        X b w-X a w = H (fun u => X u w) -
          G ((fun u => X (b+u) w-X b w),(e w : Real)-(b : Real))} = 0 := by
  sorry
