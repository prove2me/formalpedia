-- Prove2me | Theorems.hex_61.hex_26.Thm_CVQKD_Discrete_gaussian_cells
-- name    : CVQKD.Discrete.gaussian_cells
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:18:30.792974+00:00
-- url     : https://prove2.me/theorems/61263181-4249-5245-9de1-212ea1650ed8
-- title:
--   gaussian cells (Discrete.Matching.Envelope)
-- statement:
--   In the `CVQKD.Discrete.Matching.Envelope` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.gaussian_cells`) establishes the following result: The actual eight-dimensional finite announcements have a common reference for every mixture of centered isotropic conditional densities.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 9 definition bundles and 7 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.gaussian_cells` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.gaussian_cells (hn : 4 ∣ n) (q : Quantization) {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ i ∂μ, 0 < s i) {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ i ∂μ, Positive (σ i)) (hσ1 : ∀ᵐ i ∂μ, realTrace (σ i) = 1) {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m)) (hp : ∀ᵐ x ∂sampleMeasure n m, Positive (f x)) (A : ℝ) (hd : ∀ᵐ y ∂volume, operator (wordMar...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Matching/Envelope.lean#L39-L70

import Definitions.hex_82.hex_10.Def_CVQKD_Discrete_Matching_Cells
import Definitions.hex_bb.hex_eb.Def_CVQKD_Discrete_Matching_Envelope
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD
open CVQKD.Discrete
open CVQKD.VirtualSymmetry CVQKD.Heterodyne CVQKD.Fock
variable {n m t l : ℕ} {q : Quantization}
open ContinuousLinearMap
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [SeparableSpace E]
variable {L : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]

theorem CVQKD.Discrete.gaussian_cells (hn : 4 ∣ n) (q : Quantization)
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ i ∂μ, 0 < s i)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ i ∂μ, Positive (σ i)) (hσ1 : ∀ᵐ i ∂μ, realTrace (σ i) = 1)
    {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m))
    (hp : ∀ᵐ x ∂sampleMeasure n m, Positive (f x)) (A : ℝ)
    (hd : ∀ᵐ y ∂volume, operator (wordMarginal f y) ≤
      A • operator (gaussianEveReference n s σ μ y)) :
    CellBound hn q f A := by sorry
