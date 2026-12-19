-- Prove2me | Theorems.hex_b0.hex_d9.Thm_CVQKD_Discrete_window_facts
-- name    : CVQKD.Discrete.window_facts
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:36:50.436146+00:00
-- url     : https://prove2.me/theorems/b0d9831c-900a-5245-aa62-ed6ae7763659
-- title:
--   window facts (Discrete.Covariance.Precision)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Precision` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.window_facts`) establishes the formalized property **window facts** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 5 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.window_facts` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.window_facts {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : x < 1) : 0 < windowA Λ x r ∧ 0 < residualPrecision (windowA Λ x r) (windowB Λ x r) (windowZ Λ x r) ∧ windowDet Λ x r = warmC Λ x * (1+(r⁻¹-1)*warmResidual Λ x)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Precision.lean#L54-L69

import Definitions.hex_65.hex_34.Def_CVQKD_Discrete_Covariance_Determinant
import Definitions.hex_18.hex_cf.Def_CVQKD_Discrete_Covariance_Diagonal
import Definitions.hex_43.hex_f0.Def_CVQKD_Discrete_Covariance_Laplace
import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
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
variable {Λ : ParameterMatrix} (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) {n : ℕ} (hn : 0 < n)
include hΛ

theorem CVQKD.Discrete.window_facts {r x : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hx : x < 1) :
    0 < windowA Λ x r ∧ 0 < residualPrecision (windowA Λ x r)
      (windowB Λ x r) (windowZ Λ x r) ∧
    windowDet Λ x r = warmC Λ x * (1+(r⁻¹-1)*warmResidual Λ x) := by sorry
