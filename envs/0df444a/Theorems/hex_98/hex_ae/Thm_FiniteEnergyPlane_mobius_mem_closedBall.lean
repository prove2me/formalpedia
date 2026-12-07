-- Prove2me | Theorems.hex_98.hex_ae.Thm_FiniteEnergyPlane_mobius_mem_closedBall
-- name    : FiniteEnergyPlane.mobius_mem_closedBall
-- status  : Proved
-- author  : @Mazecto
-- created : 2026-12-06T17:50:18.098055+00:00
-- url     : https://prove2.me/theorems/98aef0bb-815b-5d2d-9f7f-1bbdbcc53f64
-- title:
--   Disk automorphisms map the closed unit disk into itself
-- statement:
--   Let $a\in\mathbb{C}$ with $|a|<1$, $\alpha\in\mathbb{R}$, and $z\in\mathbb{C}$ with $|z|\le 1$. Then $1-\bar a z\ne 0$ and
--   $$\Big|\,e^{i\alpha}\,\frac{z-a}{1-\bar a z}\Big|\le 1 .$$
--
--   Role: the basic mapping property of the automorphisms $\varphi_{a,\alpha}(z)=e^{i\alpha}(z-a)/(1-\bar a z)$ of the unit disk on its closure, used whenever maps on the closed disk are reparametrized by them.
--
--   **Formalization Note** The conjugate is `starRingEnd ℂ`; membership is `z ∈ closedBall (0 : ℂ) 1`.
-- source:
--   Standard

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

namespace FiniteEnergyPlane

open Metric
open scoped ContDiff

/-- For `‖a‖ < 1`, `α` real and `z` in the closed unit disk, the denominator `1 - ā z` does not vanish and the disk automorphism `e^{iα} (z - a) / (1 - ā z)` maps `z` into the closed unit disk. -/
theorem mobius_mem_closedBall (a : ℂ) (ha : ‖a‖ < 1) (α : ℝ) (z : ℂ)
    (hz : z ∈ closedBall (0 : ℂ) 1) :
    1 - (starRingEnd ℂ) a * z ≠ 0 ∧
      Complex.exp (α * Complex.I) * ((z - a) / (1 - (starRingEnd ℂ) a * z)) ∈
        closedBall (0 : ℂ) 1 := by
  sorry

end FiniteEnergyPlane
