-- Prove2me | Theorems.hex_86.hex_2e.Thm_CVQKD_Discrete_marginal_power_sum
-- name    : CVQKD.Discrete.marginal_power_sum
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:20:49.392989+00:00
-- url     : https://prove2.me/theorems/862e09ac-5b99-54e3-8292-0d8c8e1dfb9e
-- title:
--   marginal power sum (Discrete.Moment.Values)
-- statement:
--   In the `CVQKD.Discrete.Moment.Values` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.marginal_power_sum`) establishes the formalized property **marginal power sum** within the moment-matrix rows, thermal majorants, spectral weights, and marginal moment formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 4 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.marginal_power_sum` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.marginal_power_sum {z : ℝ} (hz : 0 < z) : HasSum (fun i => (finiteUnconditionalWeight n Λ i)^z) (marginalPower n Λ z)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Moment/Values.lean#L30-L35

import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_d8.hex_d5.Def_CVQKD_Discrete_Moment_Thermal
import Definitions.hex_2b.hex_73.Def_CVQKD_Discrete_Moment_Values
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
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (n : ℕ)
include hΛ

theorem CVQKD.Discrete.marginal_power_sum {z : ℝ} (hz : 0 < z) :
    HasSum (fun i => (finiteUnconditionalWeight n Λ i)^z) (marginalPower n Λ z) := by sorry
