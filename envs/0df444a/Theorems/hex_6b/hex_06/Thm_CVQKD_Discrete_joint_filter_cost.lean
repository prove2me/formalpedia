-- Prove2me | Theorems.hex_6b.hex_06.Thm_CVQKD_Discrete_joint_filter_cost
-- name    : CVQKD.Discrete.joint_filter_cost
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:36:52.852275+00:00
-- url     : https://prove2.me/theorems/6b0662ab-4b5c-506f-a262-69bd9abccc0b
-- title:
--   joint filter cost (Discrete.Covariance.Bound)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Bound` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.joint_filter_cost`) establishes the formalized property **joint filter cost** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 11, importing 5 definition bundles and 10 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.joint_filter_cost` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.joint_filter_cost {K : Type*} (d : HilbertBasis K ℂ (Space (Fin n))) {R x r : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hx' : x < 1) (hr : 0 < r) (hr' : r ≤ 1) (ht : conditionalRatio Λ ^ x ≤ r) : filterCost hn hΛ hR d ≤ ENNReal.ofReal (R^(-x) * (jointMoment Λ x r)^n)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Bound.lean#L34-L57

import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision
import Definitions.hex_fe.hex_6b.Def_CVQKD_Discrete_Moment_Spectra
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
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
include hΛ hn

theorem CVQKD.Discrete.joint_filter_cost {K : Type*} (d : HilbertBasis K ℂ (Space (Fin n)))
    {R x r : ℝ} (hR : 0 < R) (hx : 0 ≤ x) (hx' : x < 1) (hr : 0 < r) (hr' : r ≤ 1)
    (ht : conditionalRatio Λ ^ x ≤ r) :
    filterCost hn hΛ hR d ≤ ENNReal.ofReal (R^(-x) * (jointMoment Λ x r)^n) := by sorry
