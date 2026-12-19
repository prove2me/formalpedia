-- Prove2me | Theorems.hex_ca.hex_9c.Thm_CVQKD_Amplitude_finiteReducing_inverse
-- name    : CVQKD.Amplitude.finiteReducing_inverse
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:08.195291+00:00
-- url     : https://prove2.me/theorems/ca9c8f8b-f357-511c-937f-56090c2987ca
-- title:
--   finite Reducing inverse (Amplitude.FiniteFrame)
-- statement:
--   In the `CVQKD.Amplitude.FiniteFrame` component of *Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe*, this theorem (`CVQKD.Amplitude.finiteReducing_inverse`) establishes the following result: Finite coercivity constructs the inverse image inside the reducing space.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Main.finite_key_security` and `CVQKD.Main.finite_key_security_grid` (topological level 0, importing 1 definition bundle and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Amplitude.finiteReducing_inverse` from `aleverrier/cvqkd` at commit `4bbf5863f8fe1c9bc35c8d7b09a591834268ce76` (signature: `theorem CVQKD.Amplitude.finiteReducing_inverse (S : Submodule ℂ H) [FiniteDimensional ℂ S] (τ : H →L[ℂ] H) {c : ℝ} (hc : 0 < c) (hcomm : τ ∘L S.starProjection = S.starProjection ∘L τ) (hdom : S.starProjection ≤ c • τ) {ψ : H} (hψ : ψ ∈ S) : ∃ h : H, h ∈ S ∧ τ h = ψ ∧ ‖h‖ ≤ c * ‖ψ‖ ∧ (inner ℂ h (τ h)).re ≤ c * ‖ψ‖ ^ 2`). Per the v0.36 paper's AI disclosure: Anthony Leverrier proposed, directed, and takes responsibility for the project; OpenAI's GPT-6 Astra audited the earlier security proofs, developed the finite-key proof strategy (including the pre-postprocessing operator inequality), and carried out the complete Lean 4 formalisation; both OpenAI's GPT-6 Astra and Google's Gemini 4 Neon were used for drafting, reviewing, and editing the manuscript. Migration to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers and reuse of verified shared dm-cvqkd modules) and verification were carried out by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of Gaussian-modulated CVQKD without active symmetrisation" (v0.36), Lean 4 release aleverrier/cvqkd@4bbf5863f8fe; https://github.com/aleverrier/cvqkd/blob/4bbf5863f8fe1c9bc35c8d7b09a591834268ce76/formal/CVQKD/Amplitude/FiniteFrame.lean#L14-L64

import Definitions.hex_f5.hex_b7.Def_CVQKD_Operator_PositiveMixture
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

noncomputable section
/-! Finite reducing-subspace reconstruction. No inverse is taken on the
ambient Hilbert space; coefficients are complex and vectors are not normalized. -/
set_option backward.isDefEq.respectTransparency false
open scoped ComplexOrder
open MeasureTheory Filter ContinuousLinearMap
open CVQKD
variable {H X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [MeasurableSpace X] {μ : Measure X}
omit [CompleteSpace H]

theorem CVQKD.Amplitude.finiteReducing_inverse (S : Submodule ℂ H) [FiniteDimensional ℂ S]
    (τ : H →L[ℂ] H) {c : ℝ} (hc : 0 < c)
    (hcomm : τ ∘L S.starProjection = S.starProjection ∘L τ)
    (hdom : S.starProjection ≤ c • τ) {ψ : H} (hψ : ψ ∈ S) :
    ∃ h : H, h ∈ S ∧ τ h = ψ ∧ ‖h‖ ≤ c * ‖ψ‖ ∧
      (inner ℂ h (τ h)).re ≤ c * ‖ψ‖ ^ 2 := by sorry
