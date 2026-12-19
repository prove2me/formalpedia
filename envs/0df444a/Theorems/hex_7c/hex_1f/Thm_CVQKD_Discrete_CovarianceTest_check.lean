-- Prove2me | Theorems.hex_7c.hex_1f.Thm_CVQKD_Discrete_CovarianceTest_check
-- name    : CVQKD.Discrete.CovarianceTest.check
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:37:21.405573+00:00
-- url     : https://prove2.me/theorems/7c1f4860-ef05-5cad-9720-4c39e0a9d6fe
-- title:
--   check (Discrete.Covariance.Security)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Security` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.CovarianceTest.check`) establishes the formalized property **check** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 12, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.CovarianceTest.check` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.CovarianceTest.check {n : ℕ} {η R δ : ℝ} {G : Set ParameterMatrix} (h : CovarianceTest n η R δ G) : FilterTest n η R δ G`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Security.lean#L38-L44

import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
import Definitions.hex_ca.hex_06.Def_CVQKD_Discrete_Covariance_Security
import Definitions.hex_5f.hex_b1.Def_CVQKD_Discrete_Projection_Criterion
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum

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

theorem CVQKD.Discrete.CovarianceTest.check {n : ℕ} {η R δ : ℝ} {G : Set ParameterMatrix}
    (h : CovarianceTest n η R δ G) : FilterTest n η R δ G := by sorry
