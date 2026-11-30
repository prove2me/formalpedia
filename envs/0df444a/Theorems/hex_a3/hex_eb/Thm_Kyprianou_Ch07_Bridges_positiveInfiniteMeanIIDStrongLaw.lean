-- Prove2me | Theorems.hex_a3.hex_eb.Thm_Kyprianou_Ch07_Bridges_positiveInfiniteMeanIIDStrongLaw
-- name    : Kyprianou.Ch07.Bridges.positiveInfiniteMeanIIDStrongLaw
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T20:52:09.033665+00:00
-- url     : https://prove2.me/theorems/a3eb37dd-1210-5815-8973-2783b253005f
-- title:
--   IID strong law with infinite positive mean and finite negative mean
-- statement:
--   Truncate the positive part at each natural level and subtract the integrable negative part. The transformed sequence remains IID and integrable, and its strong law applies simultaneously at all truncation levels. Its means are arbitrarily large by monotone convergence. Since each truncated observation is at most the original observation, the original empirical averages eventually exceed each real bound.
-- source:
--   Kyprianou (2006), Exercise 7.2(iv), one-sided infinite mean.

import Theorems.hex_38.hex_87.Thm_Kyprianou_Ch01_iidRealMarkStrongLawBridge
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch07.Bridges.positiveInfiniteMeanIIDStrongLaw {Omega : Type} [MeasurableSpace Omega] (P : Measure Omega) [IsProbabilityMeasure P]
    (D : Nat → Omega → Real) (hm : ∀ n, Measurable (D n))
    (hI : iIndepFun D P) (hId : ∀ n, IdentDistrib (D n) (D 0) P P)
    (hPos : (∫⁻ w, ENNReal.ofReal (D 0 w) ∂P) = ⊤)
    (hNeg : (∫⁻ w, ENNReal.ofReal (-D 0 w) ∂P) < ⊤) :
    ∀ᵐ w ∂P, Tendsto (fun n : Nat => (n : Real)⁻¹ *
      ∑ i ∈ Finset.range n, D i w) atTop atTop := by
  sorry
