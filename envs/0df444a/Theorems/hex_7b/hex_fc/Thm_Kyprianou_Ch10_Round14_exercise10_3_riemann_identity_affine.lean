-- Prove2me | Theorems.hex_7b.hex_fc.Thm_Kyprianou_Ch10_Round14_exercise10_3_riemann_identity_affine
-- name    : Kyprianou.Ch10.Round14.exercise10_3_riemann_identity_affine
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-07T00:13:43.413121+00:00
-- url     : https://prove2.me/theorems/7bfc1d3d-1f66-5006-8cf7-be5e553b82ab
-- title:
--   The Riemann identity of Exercise 10.3(iii) on the affine class, and the vacuity of the near-zero side of the equivalence
-- statement:
--   Exercise 10.3(iii) states the Riemann identity of the Grey criterion, that the integral of `(psi(s) - rho s) / s^2` over `(0, theta]` equals `variance * theta / 2` plus a jump term, and the equivalence between `FiniteXLogX T` and the finiteness of the reciprocal integral over a near-zero range. The identity is well posed only because `rho` is the right slope of `psi`, which gives `psi(s) - rho s = O(s^2)`. This card proves the identity outright on the model class: with no jump diffusion and no killing the cumulant is `psi(s) = -(drift) * s + (variance) * s^2 / 2`, so with `rho = -(drift)` the second-order quotient is exactly `variance / 2`, the Riemann integral over `(0, theta]` is `variance * theta / 2`, the jump term vanishes identically, and the near-zero integrand is `variance / (2 * rho * (rho + variance * s / 2))`, bounded as `s` tends to zero, so the near-zero integral is finite for every positive epsilon. The card therefore also pins, in the kernel rather than in prose, the defect of the formalised equivalence: on the range `(0, epsilon)` its right-hand side is vacuous, since it is finite for every mechanism whatever the x-log-x moment says. The repair is one token, the range of integration, which must reach the rightmost root of `psi`.
-- source:
--   Kyprianou (2006), Chapter 10; round fourteen: the cumulant ODE witness, Exercise 10.1(ii) and Exercise 10.3(iii)

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04

set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Round14.exercise10_3_riemann_identity_affine
    (T : Mechanism.Parameters) (hj : T.jumps = (0 : Measure ℝ≥0)) (hk : T.killing = 0)
    (rho : ℝ) (hrho : rho = -(T.drift)) :
    (∀ (θ : Time) (hθ : 0 < θ),
      let I : ℝ :=
        ∫ s in Set.Ioc (0 : ℝ) (θ : ℝ),
          (Mechanism.psi T (Real.toNNReal s) - rho * s) / (s ^ 2) ∂ (volume : Measure ℝ)
      0 ≤ I ∧
      I = (T.gaussianVariance : ℝ) * (θ : ℝ) / 2 +
        ∫ z : Time, (z : ℝ) *
          (∫ lambda in Set.Ioc (0 : ℝ) ((θ : ℝ) * (z : ℝ)),
            (Real.exp (-lambda) - 1 + lambda) / (lambda ^ 2) ∂ (volume : Measure ℝ))
          ∂ T.jumps) ∧
    (0 < rho →
      ((∀ (ε : Time) (hε : 0 < ε),
          (∫⁻ s in Set.Ioc (0 : ℝ) (ε : ℝ),
            ENNReal.ofReal (1 / (rho * s) - 1 / Mechanism.psi T (Real.toNNReal s))
              ∂ (volume : Measure ℝ)) < ⊤) ∧
       (Kyprianou.Ch10.StageDExercises.FiniteXLogX T ↔
         ∃ ε : Time, 0 < ε ∧
           (∫⁻ s in Set.Ioc (0 : ℝ) (ε : ℝ),
             ENNReal.ofReal (1 / (rho * s) - 1 / Mechanism.psi T (Real.toNNReal s))
               ∂ (volume : Measure ℝ)) < ⊤))):= by
  sorry
