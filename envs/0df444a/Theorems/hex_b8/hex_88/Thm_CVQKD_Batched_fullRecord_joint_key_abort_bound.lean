-- Prove2me | Theorems.hex_b8.hex_88.Thm_CVQKD_Batched_fullRecord_joint_key_abort_bound
-- name    : CVQKD.Batched.fullRecord_joint_key_abort_bound
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:30:03.150332+00:00
-- url     : https://prove2.me/theorems/b8889dd6-f4cd-5998-93e9-b0e62efb8fd7
-- title:
--   full Record joint key abort bound (V035.ClassicalInterface)
-- statement:
--   In the `CVQKD.V035.ClassicalInterface` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Batched.fullRecord_joint_key_abort_bound`) establishes the following result: Full-record optical-to-classical interface, with unrestricted actual input and the same subnormalised witness throughout. The contributed joint extraction theorem is used on the actual two raw keys and full transcript. The distinguishing norm is for the canonical complete batched output.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 4, importing 31 definition bundles and 10 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Batched.fullRecord_joint_key_abort_bound` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Batched.fullRecord_joint_key_abort_bound {L : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ] {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l) {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ) (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1) (real witness : Records n → HermitianTC E) (hr : Integrable real (recordMeasure n)) (hw : Integrable witnes...`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/V035/ClassicalInterface.lean#L52-L128

import Definitions.hex_ec.hex_b3.Def_CVQKD_Batched_Native
import Definitions.hex_16.hex_79.Def_CVQKD_Batched_Output
import Definitions.hex_2d.hex_dc.Def_CVQKD_Batched_Protocol
import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_f8.hex_a6.Def_CVQKD_HolevoScore_Kernel_Output
import Definitions.hex_96.hex_d4.Def_CVQKD_HolevoScore_Kernel_Prehash
import Definitions.hex_85.hex_1b.Def_CVQKD_Integration_ThresholdFields
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4e.hex_79.Def_CVQKD_Parallel_Reconciliation_PrehashActual_GaussExt
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_51.hex_f2.Def_CVQKD_Security_ClassicalRefinement
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt
import Definitions.hex_ae.hex_b7.Def_CVQKD_V035Parallel_Classical_Extraction
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The contributed classical extraction theorem applied to the existing
batched protocol. The same full-record witness supplies both approximation
and domination. Verification, good-map contraction and the m+r leakage
allowance are derived here; no second protocol or output state is introduced.
The complete actual abort output and actual retained marginal are preserved. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Batched
open CVQKD.HolevoScore CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation CVQKD.Parallel.Extraction CVQKD.SecondSimplification CVQKD.Security CVQKD.Integration
variable {n m r : ℕ} {q : Quantization} {V : Type*} [Fintype V]
  [MeasurableSpace V] [MeasurableSingletonClass V]
  (P : KernelProtocol n m r q V)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]
  {K F : Type*} [Fintype K] [Fintype F] [DecidableEq K] [Nonempty K]

theorem CVQKD.Batched.fullRecord_joint_key_abort_bound
    {L : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
    {s : L → ℝ} (hs : Measurable s) (hs0 : ∀ᵐ l ∂μ, 0 < s l)
    {σ : L → HermitianTC E} (hσ : AEStronglyMeasurable σ μ)
    (hσ0 : ∀ᵐ l ∂μ, Positive (σ l)) (hσ1 : ∀ᵐ l ∂μ, realTrace (σ l) ≤ 1)
    (real witness : Records n → HermitianTC E)
    (hr : Integrable real (recordMeasure n)) (hw : Integrable witness (recordMeasure n))
    (hrp : ∀ᵐ xy ∂recordMeasure n, Positive (real xy))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (witness xy))
    (hrm : (∫ xy, realTrace (real xy) ∂recordMeasure n) ≤ 1)
    (hwm : (∫ xy, realTrace (witness xy) ∂recordMeasure n) ≤ 1)
    (A d : ℝ) (hA : 0 ≤ A)
    (herr : (∫ xy, ‖P.test.event.indicator real xy - witness xy‖
      ∂recordMeasure n) ≤ d)
    (hdom : ∀ᵐ y ∂(volume : Measure (Outcome n)),
      operator (densityIntegral (fun x => witness (x,y)) volume) ≤
        A • operator (gaussianEveReference n s σ μ y))
    (p : F → ℝ) (hp : ProbabilityWeights p)
    (hash : F → RawTargets n → K) (hh : TwoUniversal p hash)
    (ell : ℕ) (hcard : Fintype.card K = 2 ^ ell) :
    (1 / 2 : ℝ) * ‖actualFlaggedKeyState P p hash real -
      idealFlaggedKeyState P p hash real‖ ≤ d + (2 : ℝ) ^ (-(r : ℤ)) +
        (1 / 2 : ℝ) * Real.sqrt ((2 : ℝ) ^ ell * P.prehashCoefficient A) := by sorry
