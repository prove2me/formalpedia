-- Prove2me | Theorems.hex_4e.hex_f2.Thm_CVQKD_Operator_trace_rankOne_integral_eq_mass
-- name    : CVQKD.Operator.trace_rankOne_integral_eq_mass
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:08.36493+00:00
-- url     : https://prove2.me/theorems/4ef23dbc-32ab-51f9-99ee-a812744008f2
-- title:
--   trace rank One integral eq mass (Operator.PositiveMixture)
-- statement:
--   In the `CVQKD.Operator.PositiveMixture` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Operator.trace_rankOne_integral_eq_mass`) establishes the formalized property **trace rank One integral eq mass** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 2 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Operator.trace_rankOne_integral_eq_mass` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Operator.trace_rankOne_integral_eq_mass {ι : Type*} [Countable ι] (b : HilbertBasis ι ℂ H) [IsFiniteMeasure μ] {ψ : X → H} (hψ : AEStronglyMeasurable ψ μ) (hnorm : ∀ᵐ x ∂μ, ‖ψ x‖ = 1) : positiveOperatorTrace (∫ x, InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ) = μ Set.univ`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Operator/PositiveMixture.lean#L121-L146

import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Definitions.hex_44.hex_52.Def_CVQKD_Operator_PositiveTrace

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ENNReal ComplexConjugate
open MeasureTheory
open CVQKD
open CVQKD.Operator
variable {X H : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem CVQKD.Operator.trace_rankOne_integral_eq_mass {ι : Type*} [Countable ι]
    (b : HilbertBasis ι ℂ H) [IsFiniteMeasure μ] {ψ : X → H}
    (hψ : AEStronglyMeasurable ψ μ) (hnorm : ∀ᵐ x ∂μ, ‖ψ x‖ = 1) :
    positiveOperatorTrace (∫ x, InnerProductSpace.rankOne ℂ (ψ x) (ψ x) ∂μ) = μ Set.univ := by sorry
