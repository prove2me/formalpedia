-- Prove2me | Theorems.hex_7f.hex_a0.Thm_Kyprianou_Ch07_allTimeInfimumLaplaceLimit
-- name    : Kyprianou.Ch07.allTimeInfimumLaplaceLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-30T07:22:55.64817+00:00
-- url     : https://prove2.me/theorems/7fa0976b-b7f6-5133-a03f-dc42eea1091d
-- title:
--   All-time spectrally negative infimum Laplace transform
-- statement:
--   For a spectrally negative Lévy process which is not nonincreasing, the all-time infimum exponential reward, with zero weight on paths unbounded below, has expectation equal to the nonnegative clipped secant infimum times the Laplace parameter divided by the exponent.
-- source:
--   Kyprianou (2006), Chapter 6 killed ladder regeneration.

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Theorems.hex_3b.hex_ff.Thm_AvramDividend_Classical_levy_path_bddBelow_finite_horizon
import Theorems.hex_e8.hex_b2.Thm_Kyprianou_Ch04_runningInfimumExpRewardProperties
import Theorems.hex_b3.hex_ee.Thm_Kyprianou_Ch04_lowerBoundIffPositiveInfimumReward
import Theorems.hex_98.hex_c3.Thm_Kyprianou_Ch04_boundedAntitoneRewardIntegralLimit
import Theorems.hex_c4.hex_f5.Thm_Kyprianou_Ch04_limitingDrawdown_LaplaceTransform
import Theorems.hex_84.hex_70.Thm_Kyprianou_Ch04_fixedHorizonSignedExtremaLaplaceEquality
open MeasureTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Classical

namespace Kyprianou.Ch07
theorem allTimeInfimumLaplaceLimit {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega)
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (L : SpectrallyNegativeLevy P F)
    (hNot : ¬ ∀ᵐ w ∂P, Antitone (fun t : NNReal => L.X t w))
    (beta : ℝ) (hb : 0 < beta) :
    (∫ w, if BddBelow (range (fun t : NNReal => L.X t w))
      then Real.exp (beta * sInf (range (fun t : NNReal => L.X t w))) else 0 ∂P) =
      max 0 (sInf ((fun theta : ℝ => L.ψ theta / theta) '' Ioi 0)) * beta / L.ψ beta := by
  sorry
end Kyprianou.Ch07
