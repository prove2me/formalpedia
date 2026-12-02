-- Prove2me | Theorems.hex_95.hex_32.Thm_DeGiorgi_log_gradient_bound_of_supersolution
-- name    : DeGiorgi.log_gradient_bound_of_supersolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:26:41.983477+00:00
-- url     : https://prove2.me/theorems/953243fb-a113-58d8-b88d-1249af56f2ad
-- title:
--   De Giorgi: log gradient bound of supersolution
-- statement:
--   Logarithmic gradient bound for positive supersolutions.
--
--   If `u > 0` satisfies `-∇·(A∇u) ≥ 0` on `Ω`, then for every smooth cutoff
--   `φ` supported in `Ω`:
--   `∫_Ω φ² |∇u|²/u² ≤ 4Λ ∫_Ω |∇φ|²`.
--
--   Equivalently, setting `v = -log u`: `∫_Ω φ² |∇v|² ≤ 4Λ ∫_Ω |∇φ|²`.
--
--   Proof: apply `log_gradient_bound_eps` for each `ε > 0` to get
--   `∫ φ²|∇u|²/(u+ε)² ≤ 4Λ ∫ |∇φ|²`, then send `ε → 0`. Since
--   `u > 0` on `Ω`, the integrand `φ²|∇u|²/(u+ε)²` increases monotonically
--   to `φ²|∇u|²/u²` as `ε ↘ 0`. By monotone convergence, the limit integral
--   satisfies the same bound.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/LogGradient.lean#L1164-L1336
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Crossover/LogGradient.lean#L1164-L1336

import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Definitions.hex_9e.hex_77.Def_DeGiorgi_Crossover_LocalIntegrability
import Definitions.hex_ee.hex_1b.Def_DeGiorgi_Oscillation
import Definitions.hex_86.hex_39.Def_DeGiorgi_SobolevChainRule
import Definitions.hex_30.hex_6c.Def_DeGiorgi_UnitBallApproximation
import Definitions.hex_19.hex_f3.Def_DeGiorgi_Localization
import Definitions.hex_c9.hex_ad.Def_DeGiorgi_Supersolutions
import Definitions.hex_ec.hex_c0.Def_DeGiorgi_Crossover_LogGradient
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology RealInnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "Cmo" =>
  ((volume.real (Metric.ball (0 : E) 1)) ^ (-(1 / 2 : ℝ)) * C_poinc_val d)

theorem DeGiorgi.log_gradient_bound_of_supersolution
    {Ω : Set E} (hΩ : IsOpen Ω)
    (A : EllipticCoeff d Ω)
    {u : E → ℝ}
    (hu_pos : ∀ x ∈ Ω, 0 < u x)
    (hsuper : IsSupersolution A u)
    {φ : E → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hφ_cs : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ Ω)
    (hw_u : MemW1pWitness 2 u Ω) :
    ∫ x in Ω, φ x ^ 2 * ‖hw_u.weakGrad x‖ ^ 2 / (u x) ^ 2 ≤
      4 * A.Λ / A.lam * ∫ x in Ω, ‖fderiv ℝ φ x‖ ^ 2 := by sorry
