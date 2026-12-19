-- Prove2me | Theorems.hex_c9.hex_ab.Thm_CVQKD_Discrete_geometric_parseval
-- name    : CVQKD.Discrete.geometric_parseval
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:32:39.462933+00:00
-- url     : https://prove2.me/theorems/c9ab1b0b-72d2-5417-a6c3-e03aaf9162cf
-- title:
--   geometric parseval (Discrete.Covariance.Geometric)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Geometric` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.geometric_parseval`) establishes the formalized property **geometric parseval** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 5, importing 6 definition bundles and 5 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.geometric_parseval` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.geometric_parseval {r : ℝ} (h : 0 < r) (h1 : r ≤ 1) (m : ℂ) (u : Mode) : (∑' j : ℕ, ENNReal.ofReal (r * r^j * ‖inner ℂ (displacement m (oneModeBasis j)) u‖^2)) = ∫⁻ z : ℂ, ENNReal.ofReal (testWindow r m z * ‖inner ℂ (oneModeCoherent z) u‖^2)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Geometric.lean#L76-L87

import Definitions.hex_df.hex_5a.Def_CVQKD_Components_OneModeDisplacement
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_d4.hex_a2.Def_CVQKD_Discrete_Covariance_Geometric
import Definitions.hex_18.hex_18.Def_CVQKD_Discrete_Covariance_Tilt
import Definitions.hex_43.hex_46.Def_CVQKD_Discrete_FockColumns
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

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

theorem CVQKD.Discrete.geometric_parseval {r : ℝ} (h : 0 < r) (h1 : r ≤ 1) (m : ℂ) (u : Mode) :
    (∑' j : ℕ, ENNReal.ofReal (r * r^j * ‖inner ℂ (displacement m (oneModeBasis j)) u‖^2)) =
      ∫⁻ z : ℂ, ENNReal.ofReal (testWindow r m z * ‖inner ℂ (oneModeCoherent z) u‖^2) := by sorry
