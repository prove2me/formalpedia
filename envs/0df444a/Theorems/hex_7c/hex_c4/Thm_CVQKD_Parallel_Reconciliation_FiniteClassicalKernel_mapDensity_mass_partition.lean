-- Prove2me | Theorems.hex_7c.hex_c4.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_mapDensity_mass_partition
-- name    : CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_mass_partition
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:30:54.538325+00:00
-- url     : https://prove2.me/theorems/7cc401ea-19f5-5ab9-9400-81a935de17ff
-- title:
--   map Density mass partition (Security.ClassicalRefinement)
-- statement:
--   In the `CVQKD.Security.ClassicalRefinement` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_mass_partition`) establishes the following result: Two complementary actual kernels exhaust the input mass, with positive integrability established before adding their output trace integrals.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 3 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_mass_partition` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_mass_partition {J : Type*} [Fintype J] (K : FiniteClassicalKernel X I) (L : FiniteClassicalKernel X J) (hKL : ∀ x, (∑ i, K.weight i x) + (∑ j, L.weight j x) = 1) {w : X → HermitianTC E} (hi : Integrable w μ) (hp : ∀ᵐ x ∂μ, Positive (w x)) : (∑ i, realTrace (K.mapDensity w μ i)) + (∑ j, realTrace (L.mapDensity w μ j)) = ∫ x, realTrace (w x) ∂μ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Security/ClassicalRefinement.lean#L106-L132

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section
/-! Retain an actual Option-valued decoded output in a finite classical kernel.
Existence on accepted support is proved by callers, not silently totalised. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.Parallel.Reconciliation.FiniteClassicalKernel
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {X I A : Type*} [MeasurableSpace X] [Fintype I] [Fintype A] [DecidableEq A]
  [MeasurableSpace (Option A)] [MeasurableSingletonClass (Option A)]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E] {μ : Measure X}
omit [Fintype A] [DecidableEq A] [MeasurableSpace (Option A)] [MeasurableSingletonClass (Option A)]

theorem CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_mass_partition {J : Type*} [Fintype J]
    (K : FiniteClassicalKernel X I) (L : FiniteClassicalKernel X J)
    (hKL : ∀ x, (∑ i, K.weight i x) + (∑ j, L.weight j x) = 1)
    {w : X → HermitianTC E} (hi : Integrable w μ)
    (hp : ∀ᵐ x ∂μ, Positive (w x)) :
    (∑ i, realTrace (K.mapDensity w μ i)) + (∑ j, realTrace (L.mapDensity w μ j)) =
      ∫ x, realTrace (w x) ∂μ := by sorry
