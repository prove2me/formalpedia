-- Prove2me | Theorems.hex_8f.hex_02.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_mapDensity_distance_le
-- name    : CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_distance_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:04.902709+00:00
-- url     : https://prove2.me/theorems/8f02b9e9-7dfd-5432-953c-b2c302babbe0
-- title:
--   map Density distance le (Parallel.Reconciliation.PrehashKernel)
-- statement:
--   In the `CVQKD.Parallel.Reconciliation.PrehashKernel` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_distance_le`) establishes the following result: A single common full-record transition contracts the genuine integrated trace-norm error into the sum of the output block trace norms.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 6, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_distance_le` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_distance_le (K : FiniteClassicalKernel X I) {f g : X → HermitianTC E} (hf : Integrable f μ) (hg : Integrable g μ) (hfp : ∀ᵐ x ∂μ, Positive (f x)) (hgp : ∀ᵐ x ∂μ, Positive (g x)) : (∑ i, ‖K.mapDensity f μ i - K.mapDensity g μ i‖) ≤ ∫ x, ‖f x - g x‖ ∂μ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Parallel/Reconciliation/PrehashKernel.lean#L97-L128

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section
/-! Finite classical outputs are finite-indexed families of the existing
`HermitianTC E`. A kernel acts on the full retained continuous record, and the
same explicit positive integral is used for a real state and its witness. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {X I E : Type*} [MeasurableSpace X] [Fintype I]
  {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
open CVQKD.Parallel.Reconciliation.FiniteClassicalKernel

theorem CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_distance_le (K : FiniteClassicalKernel X I)
    {f g : X → HermitianTC E} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfp : ∀ᵐ x ∂μ, Positive (f x)) (hgp : ∀ᵐ x ∂μ, Positive (g x)) :
    (∑ i, ‖K.mapDensity f μ i - K.mapDensity g μ i‖) ≤
      ∫ x, ‖f x - g x‖ ∂μ := by sorry
