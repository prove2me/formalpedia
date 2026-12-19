-- Prove2me | Theorems.hex_4d.hex_51.Thm_CVQKD_TraceClass_HermitianTC_densityIntegral_finset_sum
-- name    : CVQKD.TraceClass.HermitianTC.densityIntegral_finset_sum
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:23.071954+00:00
-- url     : https://prove2.me/theorems/4d51cca1-b17b-52c5-8923-7bae51599c89
-- title:
--   density Integral finset sum (TraceClass.DensityOrder)
-- statement:
--   In the `CVQKD.TraceClass.DensityOrder` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.TraceClass.HermitianTC.densityIntegral_finset_sum`) establishes the formalized property **density Integral finset sum** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: Operator order and finite sums for the actual positive density integral.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 1, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.TraceClass.HermitianTC.densityIntegral_finset_sum` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.TraceClass.HermitianTC.densityIntegral_finset_sum [SeparableSpace H] (s : Finset J) (f : J → X → HermitianTC H) (hf : ∀ j ∈ s, Integrable (f j) μ) (hp : ∀ j ∈ s, ∀ᵐ x ∂μ, Positive (f j x)) : densityIntegral (fun x => ∑ j ∈ s, f j x) μ = ∑ j ∈ s, densityIntegral (f j) μ`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/TraceClass/DensityOrder.lean#L33-L58

import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

noncomputable section
/-! Operator order and finite sums for the actual positive density integral. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory TopologicalSpace
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {X H G J : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem CVQKD.TraceClass.HermitianTC.densityIntegral_finset_sum [SeparableSpace H] (s : Finset J)
    (f : J → X → HermitianTC H) (hf : ∀ j ∈ s, Integrable (f j) μ)
    (hp : ∀ j ∈ s, ∀ᵐ x ∂μ, Positive (f j x)) :
    densityIntegral (fun x => ∑ j ∈ s, f j x) μ = ∑ j ∈ s, densityIntegral (f j) μ := by sorry
