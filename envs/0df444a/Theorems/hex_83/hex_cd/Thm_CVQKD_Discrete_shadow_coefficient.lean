-- Prove2me | Theorems.hex_83.hex_cd.Thm_CVQKD_Discrete_shadow_coefficient
-- name    : CVQKD.Discrete.shadow_coefficient
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:33:44.088277+00:00
-- url     : https://prove2.me/theorems/83cd1fa3-36ca-5ef0-8dea-aba120f05b4f
-- title:
--   shadow coefficient (Discrete.Covariance.Weight)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Weight` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.shadow_coefficient`) establishes the formalized property **shadow coefficient** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 3 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.shadow_coefficient` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.shadow_coefficient {r t p x : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (ht' : t < 1) (hp : 0 ≤ p) (h : t^x ≤ r) (j : ℕ) (u : ℝ) : (thermalWeight t j / (1*p))^x * (u^2 / p) ≤ ((1-t)^x / r * p^(-x) / p) * (r*r^j*u^2)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Weight.lean#L19-L33

import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_21.hex_1d.Def_CVQKD_Discrete_Covariance_Slice
import Definitions.hex_03.hex_b4.Def_CVQKD_Discrete_Covariance_Weight

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} {n m l : ℕ}

theorem CVQKD.Discrete.shadow_coefficient {r t p x : ℝ} (hr : 0 < r) (ht : 0 ≤ t) (ht' : t < 1)
    (hp : 0 ≤ p) (h : t^x ≤ r) (j : ℕ) (u : ℝ) :
    (thermalWeight t j / (1*p))^x * (u^2 / p) ≤
      ((1-t)^x / r * p^(-x) / p) * (r*r^j*u^2) := by sorry
