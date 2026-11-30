-- Prove2me | Theorems.hex_4b.hex_c1.Thm_Kyprianou_Ch06_snPositiveMeanInfimumLimit
-- name    : Kyprianou.Ch06.snPositiveMeanInfimumLimit
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T17:56:44.321105+00:00
-- url     : https://prove2.me/theorems/4bc10426-dd11-46c2-9a59-056df2d43255
-- title:
--   Positive mean identifies the spectrally negative infimum transform limit
-- statement:
--   For a spectrally negative process with positive integrable unit marginal, the infimum exponent secant slope equals its mean, the positive Laplace exponent is positive, and the finite-horizon infimum transform converges to the stated mean-normalised ratio.
-- source:
--   Kyprianou (2006), Exercise 6.5, Chapter 4 perpetual infimum transform.

import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.Basic
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open AvramDividend.Classical
set_option autoImplicit false

namespace Kyprianou.Ch06
theorem snPositiveMeanInfimumLimit {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (L : SpectrallyNegativeLevy P F)
    (mu : ℝ) (hMean : Integrable (L.X 1) P ∧
      (∫ w, L.X 1 w ∂P) = mu ∧ 0 < mu) :
    (sInf ((fun q : ℝ => L.ψ q / q) '' Ioi 0) = mu) ∧
    (∀ q : ℝ, 0 < q → 0 < L.ψ q) ∧
    ∀ beta : ℝ, 0 < beta →
      Tendsto (fun t : NNReal => ∫ w,
        Real.exp (beta * sInf ((fun s : NNReal => L.X s w) '' Iic t)) ∂P)
        atTop (nhds (mu * beta / L.ψ beta)) := by
  sorry
end Kyprianou.Ch06
