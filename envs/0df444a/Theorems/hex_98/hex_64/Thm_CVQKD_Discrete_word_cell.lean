-- Prove2me | Theorems.hex_98.hex_64.Thm_CVQKD_Discrete_word_cell
-- name    : CVQKD.Discrete.word_cell
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:15:44.354472+00:00
-- url     : https://prove2.me/theorems/986420d8-7594-583e-9603-4cce685a1f89
-- title:
--   word cell (Discrete.Matching.Cells)
-- statement:
--   In the `CVQKD.Discrete.Matching.Cells` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.word_cell`) establishes the formalized property **word cell** within the reconciliation coding, Bob's pretest, Alice's certification, cell decompositions, and leakage accounting framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 10 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.word_cell` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.word_cell (k : Outcome n → ℝ) (hk : Measurable k) (hk0 : ∀ y, 0 ≤ k y) (hk1 : ∀ y, k y ≤ 1) {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m)) (hp : ∀ᵐ x ∂sampleMeasure n m, Positive (f x)) {R : Outcome n → HermitianTC E} (hi : Integrable R volume) (hq : ∀ᵐ y ∂volume, Positive (R y)) (A : ℝ) (hd : ∀ᵐ y ∂volume, operator (wordMarginal f y) ≤ A • operator (R y)) : operato...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Matching/Cells.lean#L33-L65

import Definitions.hex_82.hex_10.Def_CVQKD_Discrete_Matching_Cells
import Definitions.hex_bd.hex_29.Def_CVQKD_Discrete_Matching_Matched
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_e9.hex_f0.Def_CVQKD_Discrete_Protocol_Readout
import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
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

theorem CVQKD.Discrete.word_cell (k : Outcome n → ℝ) (hk : Measurable k)
    (hk0 : ∀ y, 0 ≤ k y) (hk1 : ∀ y, k y ≤ 1)
    {f : Sample n m → HermitianTC E} (hf : Integrable f (sampleMeasure n m))
    (hp : ∀ᵐ x ∂sampleMeasure n m, Positive (f x))
    {R : Outcome n → HermitianTC E} (hi : Integrable R volume)
    (hq : ∀ᵐ y ∂volume, Positive (R y)) (A : ℝ)
    (hd : ∀ᵐ y ∂volume, operator (wordMarginal f y) ≤ A • operator (R y)) :
    operator (densityIntegral (fun x => k x.1 • f x) (sampleMeasure n m)) ≤
      A • operator (densityIntegral (selectedDensity k R) volume) := by sorry
