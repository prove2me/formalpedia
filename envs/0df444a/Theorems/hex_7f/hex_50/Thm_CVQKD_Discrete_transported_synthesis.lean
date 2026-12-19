-- Prove2me | Theorems.hex_7f.hex_50.Thm_CVQKD_Discrete_transported_synthesis
-- name    : CVQKD.Discrete.transported_synthesis
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:49.555952+00:00
-- url     : https://prove2.me/theorems/7f5052e8-368d-5de5-83ad-334789961c2a
-- title:
--   transported synthesis (Discrete.Protocol.Bessel)
-- statement:
--   In the `CVQKD.Discrete.Protocol.Bessel` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.transported_synthesis`) establishes the following result: A synthesis inequality for arbitrary complex coefficients. The bound includes the inverse Jacobian even if F maps the support outside the original cutoff domain.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 0 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.transported_synthesis` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.transported_synthesis (F : X → Y) (j : X → ℝ≥0) (hF : Measurable F) (hj : Measurable j) (hpush : (μ.withDensity fun x => (j x : ℝ≥0∞)).map F ≤ ν) (φ : Y → G) (hframe : ∀ v : G, Integrable (fun y => ‖⟪v,φ y⟫_ℂ‖ ^ 2) ν ∧ ∫ y, ‖⟪v,φ y⟫_ℂ‖ ^ 2 ∂ν ≤ ‖v‖ ^ 2) (c : X → ℂ) (hc : Integrable (fun x => c x • φ (F x)) μ) (g : X → ℝ) (hg : Integrable g μ) (hcost : ∀ᵐ x ∂μ, 0 ≤ g x ∧ ‖c x‖ ^ 2 ≤ g x * (j ...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Protocol/Bessel.lean#L41-L72

import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

noncomputable section
/-! Weighted Bessel synthesis and disjoint coefficient errors. -/
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal InnerProductSpace
open scoped NNReal
variable {X Y H G : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {μ : Measure X} {ν : Measure Y}

theorem CVQKD.Discrete.transported_synthesis (F : X → Y) (j : X → ℝ≥0)
    (hF : Measurable F) (hj : Measurable j)
    (hpush : (μ.withDensity fun x => (j x : ℝ≥0∞)).map F ≤ ν)
    (φ : Y → G)
    (hframe : ∀ v : G, Integrable (fun y => ‖⟪v,φ y⟫_ℂ‖ ^ 2) ν ∧
        ∫ y, ‖⟪v,φ y⟫_ℂ‖ ^ 2 ∂ν ≤ ‖v‖ ^ 2)
    (c : X → ℂ) (hc : Integrable (fun x => c x • φ (F x)) μ)
    (g : X → ℝ) (hg : Integrable g μ)
    (hcost : ∀ᵐ x ∂μ, 0 ≤ g x ∧ ‖c x‖ ^ 2 ≤ g x * (j x : ℝ)) :
    ‖∫ x, c x • φ (F x) ∂μ‖ ^ 2 ≤ ∫ x, g x ∂μ := by sorry
