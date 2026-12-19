-- Prove2me | Theorems.hex_a3.hex_20.Thm_CVQKD_Discrete_Tests_radial_witness
-- name    : CVQKD.Discrete.Tests.radial_witness
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:48:53.760009+00:00
-- url     : https://prove2.me/theorems/a320766a-b3d5-56b4-ac8f-814e4b6119e9
-- title:
--   radial witness (Discrete.Refined.Coupling)
-- statement:
--   In the `CVQKD.Discrete.Refined.Coupling` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.Tests.radial_witness`) establishes the formalized property **radial witness** within the refined radial-copy coupling and end-to-end finite-key discrete-modulation CVQKD security theorems framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 18, importing 18 definition bundles and 9 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.Tests.radial_witness` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.Tests.radial_witness (e : E) (he : ‖e‖ = 1) (hn : 4 ≤ n) (hn' : 4 ∣ n) (Q : Quantization) (hj : 0 < j) {η : ℝ} (h0 : 0 < η) (h1 : η < 1) (herr : errorBound n (K+j-1) η < 1) (u v : ℝ) {R δ : ℝ} (hR : 0 < R) (hd : 0 ≤ δ) (hf : FilterTest n η R δ (P.removed u v)ᶜ) : ∃ f : Sample n m → HermitianTC E, Integrable f (sampleMeasure n m) ∧ (∀ z, Positive (f z)) ∧ totalTrace (sampleMeasure n m) f ≤ 1 ...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Refined/Coupling.lean#L26-L64

import Definitions.hex_1e.hex_e5.Def_CVQKD_Channels_PM
import Definitions.hex_a3.hex_03.Def_CVQKD_Discrete_Contracted_Endpoint
import Definitions.hex_bb.hex_eb.Def_CVQKD_Discrete_Matching_Envelope
import Definitions.hex_a4.hex_e9.Def_CVQKD_Discrete_Projection_Cap
import Definitions.hex_5f.hex_b1.Def_CVQKD_Discrete_Projection_Criterion
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_ee.hex_2c.Def_CVQKD_Discrete_Protocol_Cutoff
import Definitions.hex_d5.hex_30.Def_CVQKD_Discrete_Protocol_Parameters
import Definitions.hex_e8.hex_e0.Def_CVQKD_Discrete_Protocol_Preparation
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_6d.hex_70.Def_CVQKD_Discrete_Refined_Coupling
import Definitions.hex_6a.hex_d2.Def_CVQKD_Discrete_Refined_Partition
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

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
open CVQKD.Channels CVQKD.Energy CVQKD.Security CVQKD.Parallel.Extraction
variable {K j : ℕ} {C : Constellation m} {M : Mixing m}
  (P : Tests n m C M) (N : BlockChannel n E) [SeparableSpace E]

theorem CVQKD.Discrete.Tests.radial_witness (e : E) (he : ‖e‖ = 1) (hn : 4 ≤ n) (hn' : 4 ∣ n)
    (Q : Quantization) (hj : 0 < j) {η : ℝ} (h0 : 0 < η) (h1 : η < 1)
    (herr : errorBound n (K+j-1) η < 1) (u v : ℝ) {R δ : ℝ} (hR : 0 < R) (hd : 0 ≤ δ)
    (hf : FilterTest n η R δ (P.removed u v)ᶜ) :
    ∃ f : Sample n m → HermitianTC E, Integrable f (sampleMeasure n m) ∧
      (∀ z, Positive (f z)) ∧ totalTrace (sampleMeasure n m) f ≤ 1 ∧
      CellBound hn' Q f (radialFactor n K j η R (samplingMap C M)) ∧
      (∫ z, ‖dataField P.score C M N z - f z‖ ∂sampleMeasure n m) ≤ P.radialLoss K j η u v δ := by sorry
