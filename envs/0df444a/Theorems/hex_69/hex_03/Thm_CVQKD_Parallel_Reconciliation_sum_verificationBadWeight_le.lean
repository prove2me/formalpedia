-- Prove2me | Theorems.hex_69.hex_03.Thm_CVQKD_Parallel_Reconciliation_sum_verificationBadWeight_le
-- name    : CVQKD.Parallel.Reconciliation.sum_verificationBadWeight_le
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:29.069959+00:00
-- url     : https://prove2.me/theorems/69036812-939a-5d68-a73b-24d257d5d57e
-- title:
--   sum verification Bad Weight le (Parallel.Reconciliation.PrehashVerification)
-- statement:
--   In the `CVQKD.Parallel.Reconciliation.PrehashVerification` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Parallel.Reconciliation.sum_verificationBadWeight_le`) establishes the following result: Two-universality is the explicitly displayed finite collision premise. The arbitrary guess is fixed before the seed is sampled.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Parallel.Reconciliation.sum_verificationBadWeight_le` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Parallel.Reconciliation.sum_verificationBadWeight_le (p : F → ℝ) (hp : ∀ f, 0 ≤ p f) (raw : X → Z) (guess : X → Option Z) (hash : F → Z → T) (a : F → X → ℝ) (ha : ∀ f x, a f x ≤ 1) (ε : ℝ) (hε : 0 ≤ ε) (h2 : ∀ z z' : Z, z ≠ z' → (∑ f, if hash f z = hash f z' then p f else 0) ≤ ε) (x : X) : (∑ f, verificationBadWeight p raw guess hash a f x) ≤ ε`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Parallel/Reconciliation/PrehashVerification.lean#L75-L99

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_6b.hex_cf.Def_CVQKD_Parallel_Reconciliation_PrehashVerification

noncomputable section
/-! Independent verification is sampled after a fixed decoder guess. The
proof averages the finite two-universal collision bound against the arbitrary
full density, retaining Eve and every continuous honest correlation. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {X Z F T E : Type*} [MeasurableSpace X] [Fintype Z] [Fintype F]
  [MeasurableSpace Z] [MeasurableSingletonClass Z]
  [MeasurableSpace (Option Z)] [MeasurableSingletonClass (Option Z)]
  [MeasurableSpace T] [MeasurableSingletonClass T]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
  {μ : Measure X}

theorem CVQKD.Parallel.Reconciliation.sum_verificationBadWeight_le
    (p : F → ℝ) (hp : ∀ f, 0 ≤ p f)
    (raw : X → Z) (guess : X → Option Z) (hash : F → Z → T)
    (a : F → X → ℝ) (ha : ∀ f x, a f x ≤ 1) (ε : ℝ) (hε : 0 ≤ ε)
    (h2 : ∀ z z' : Z, z ≠ z' →
      (∑ f, if hash f z = hash f z' then p f else 0) ≤ ε) (x : X) :
    (∑ f, verificationBadWeight p raw guess hash a f x) ≤ ε := by sorry
