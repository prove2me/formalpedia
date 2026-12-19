-- Prove2me | Theorems.hex_54.hex_7a.Thm_CVQKD_Discrete_tsum_finite_pairs
-- name    : CVQKD.Discrete.tsum_finite_pairs
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:37:08.697414+00:00
-- url     : https://prove2.me/theorems/547a7d5d-792b-5051-99ac-458f39eda271
-- title:
--   tsum finite pairs (Discrete.Covariance.Tensor)
-- statement:
--   In the `CVQKD.Discrete.Covariance.Tensor` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.tsum_finite_pairs`) establishes the formalized property **tsum finite pairs** within the exact covariance-test reductions, geometric ratios, and tilted moment-generating bounds framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 1 definition bundle and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.tsum_finite_pairs` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.tsum_finite_pairs (n : ℕ) (f : Fin n → I → J → ℝ≥0∞) : (∑' k : Fin n → I, ∑' j : Fin n → J, ∏ i, f i (k i) (j i)) = ∏ i, ∑' a, ∑' b, f i a b`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Covariance/Tensor.lean#L40-L44

import Definitions.hex_e3.hex_35.Def_CVQKD_Discrete_Covariance_Precision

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

theorem CVQKD.Discrete.tsum_finite_pairs (n : ℕ) (f : Fin n → I → J → ℝ≥0∞) :
    (∑' k : Fin n → I, ∑' j : Fin n → J, ∏ i, f i (k i) (j i)) =
      ∏ i, ∑' a, ∑' b, f i a b := by sorry
