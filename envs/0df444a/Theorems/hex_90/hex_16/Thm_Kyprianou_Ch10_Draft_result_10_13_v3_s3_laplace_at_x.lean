-- Prove2me | Theorems.hex_90.hex_16.Thm_Kyprianou_Ch10_Draft_result_10_13_v3_s3_laplace_at_x
-- name    : Kyprianou.Ch10.Draft.result_10_13_v3_s3_laplace_at_x
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-08T09:43:22.374709+00:00
-- url     : https://prove2.me/theorems/901660d4-0546-56c9-8764-67f50c73dcbf
-- title:
--   S3 child for result_10_13_v3: the tilted Laplace transform at x is the CBI Laplace functional (theta-differentiation + variational equation)
-- statement:
--   Let Y be a CSBP with identified mechanism T (killing zero, right slope rho >= 0), x > 0, Fam a TiltedFamily at x, I immigration parameters with phi_I(theta) = psi'(theta) - rho for theta > 0, and uR the cumulant solving the t-ODE with the Laplace identity for Y. Then for every t, theta, the Laplace transform of Y_t under the tilted law Fam.law.tilted equals exp(-x u_t(theta)) times the immigration factor exp(-int_0^t phi_I(u_{t-s}(theta)) ds). This is the theta-differentiation (S3b) + variational equation (S3c) + assembly (S3d) block that the Omega-form result_10_13_v3 needs for its Laplace-at-x clause; the one-time marginal (S3a) is the banked donor population_conditioned_laplace_on_history (f334428b).
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_19.hex_57.Def_Kyprianou_Ch10_Round21_TiltedFamily
import Theorems.hex_f3.hex_34.Thm_Kyprianou_Ch10_Grey_population_conditioned_laplace_on_history
import Mathlib.MeasureTheory.Measure.WithDensity

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (populationDensity sizeBiasedImmigration)

theorem Kyprianou.Ch10.Draft.result_10_13_v3_s3_laplace_at_x :
    ∀ (Ω : Type) (m : MeasurableSpace Ω), letI : MeasurableSpace Ω := m
    ∀ (Y : CSBPRaw Ω) (T : Mechanism.Parameters) (ρ : ℝ),
      HasBranching Y → HasPathMarkov Y → HasCadlagPaths Y →
      T.killing = 0 →
      HasRightSlope (Mechanism.psi T) (ρ : EReal) → 0 ≤ ρ →
      ∀ x : Time, 0 < x →
      ∀ Fam : Kyprianou.Ch10.Round21.TiltedFamily Y ρ x,
      ∀ (I : Immigration.Parameters) (uR : ℝ → Time → ℝ),
        Mechanism.HasCumulantODE uR T →
        (∀ (x t θ : Time),
          laplace Y x t θ =
            expNegMass (Real.toNNReal (uR (t : ℝ) θ)) (x : Mass)) →
        (∀ θ : Time, 0 < θ →
          Immigration.phi I θ =
            ENNReal.ofReal
              (deriv (fun r : ℝ => Mechanism.psi T (Real.toNNReal r))
                (θ : ℝ) - ρ)) →
        ∀ (t θ : Time),
          (∫⁻ ω, expNegMass θ (Y.process t ω) ∂ Fam.law.tilted) =
            expNegMass (Real.toNNReal (uR (t : ℝ) θ)) (x : Mass) *
              Immigration.expNegExtended
                (∫⁻ s in Set.Icc (0 : ℝ) (t : ℝ),
                  Immigration.phi I
                    (Real.toNNReal (uR ((t - Real.toNNReal s : Time) : ℝ) θ)) ∂
                    (volume : Measure ℝ)) := by
  sorry
