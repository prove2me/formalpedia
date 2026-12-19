-- Prove2me | Theorems.hex_8e.hex_50.Thm_CVQKD_HolevoScore_KernelProtocol_actual_incorrectAccepted_mass_le
-- name    : CVQKD.HolevoScore.KernelProtocol.actual_incorrectAccepted_mass_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:28:32.013142+00:00
-- url     : https://prove2.me/theorems/8e503834-2262-54ec-b7d1-5b7588a8adf3
-- title:
--   actual incorrect Accepted mass le (HolevoScore.Kernel.Correctness)
-- statement:
--   In the `CVQKD.HolevoScore.Kernel.Correctness` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.HolevoScore.KernelProtocol.actual_incorrectAccepted_mass_le`) establishes the following result: Incorrect-reconciliation accepted mass for the actual full-transcript output, with arbitrary separable Eve and no normalization by acceptance.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 1, importing 15 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.HolevoScore.KernelProtocol.actual_incorrectAccepted_mass_le` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.HolevoScore.KernelProtocol.actual_incorrectAccepted_mass_le {w : Records n → HermitianTC E} (hwi : Integrable w (recordMeasure n)) (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy)) (hwm : (∫ xy, realTrace (w xy) ∂recordMeasure n) ≤ 1) : (∑ i, realTrace (P.badKernel.mapDensity w (recordMeasure n) i)) ≤ (2 : ℝ) ^ (-(r : ℤ))`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/HolevoScore/Kernel/Correctness.lean#L124-L151

import Definitions.hex_a4.hex_1b.Def_CVQKD_HolevoScore_Kernel_Base
import Definitions.hex_42.hex_bf.Def_CVQKD_HolevoScore_Kernel_Correctness
import Definitions.hex_7e.hex_d1.Def_CVQKD_HolevoScore_Kernel_Transition
import Definitions.hex_9e.hex_e8.Def_CVQKD_Parallel_Reconciliation_AlgebraTable
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_f0.hex_54.Def_CVQKD_Parallel_Reconciliation_Quantization
import Definitions.hex_4a.hex_25.Def_CVQKD_Parallel_Reconciliation_ReferenceChannel
import Definitions.hex_2a.hex_4e.Def_CVQKD_Parallel_Reconciliation_ReferenceGeometry
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Incorrect reconciliation for the actual fixed protocol. Its independent
verification seed is sampled after the Option-valued guess, and the actual
certified-box/Bob acceptance may depend arbitrarily on the full records.
No independence of decoding and parameter estimation is used. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.HolevoScore
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry ContinuousLinearMap
open CVQKD.HolevoScore.KernelProtocol
variable {n m r : ℕ} {q : Quantization} {F : Type*} [Fintype F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  (P : KernelProtocol n m r q F)
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E]

theorem CVQKD.HolevoScore.KernelProtocol.actual_incorrectAccepted_mass_le
    {w : Records n → HermitianTC E} (hwi : Integrable w (recordMeasure n))
    (hwp : ∀ᵐ xy ∂recordMeasure n, Positive (w xy))
    (hwm : (∫ xy, realTrace (w xy) ∂recordMeasure n) ≤ 1) :
    (∑ i, realTrace (P.badKernel.mapDensity w (recordMeasure n) i)) ≤
      (2 : ℝ) ^ (-(r : ℤ)) := by sorry
