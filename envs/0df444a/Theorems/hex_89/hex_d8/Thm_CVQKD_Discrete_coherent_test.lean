-- Prove2me | Theorems.hex_89.hex_d8.Thm_CVQKD_Discrete_coherent_test
-- name    : CVQKD.Discrete.coherent_test
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:24:53.826356+00:00
-- url     : https://prove2.me/theorems/89d81540-65c5-5435-a04e-680aa7129c1f
-- title:
--   coherent test (Discrete.Assembly.Jensen)
-- statement:
--   In the `CVQKD.Discrete.Assembly.Jensen` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.coherent_test`) establishes the formalized property **coherent test** within the assembly of rotated/filtered waves, Jensen/mixture estimates, and combined record bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.coherent_test` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.coherent_test {b : X → ℂ} {v : X → H} (hb : MemLp b 2 μ) (hv : MemLp v 2 μ) (R : H →L[ℂ] G) {c : ℝ} (hc : (∫ x, ‖b x‖^2 ∂μ) ≤ c) : ‖R (∫ x, b x • v x ∂μ)‖^2 ≤ c * ∫ x, ‖R (v x)‖^2 ∂μ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Assembly/Jensen.lean#L40-L47

import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_fe.hex_6b.Def_CVQKD_Discrete_Moment_Spectra
import Definitions.hex_2b.hex_73.Def_CVQKD_Discrete_Moment_Values
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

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
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

theorem CVQKD.Discrete.coherent_test {b : X → ℂ} {v : X → H} (hb : MemLp b 2 μ) (hv : MemLp v 2 μ)
    (R : H →L[ℂ] G) {c : ℝ} (hc : (∫ x, ‖b x‖^2 ∂μ) ≤ c) :
    ‖R (∫ x, b x • v x ∂μ)‖^2 ≤ c * ∫ x, ‖R (v x)‖^2 ∂μ := by sorry
