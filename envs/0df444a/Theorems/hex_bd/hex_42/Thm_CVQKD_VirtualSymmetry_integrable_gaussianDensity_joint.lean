-- Prove2me | Theorems.hex_bd.hex_42.Thm_CVQKD_VirtualSymmetry_integrable_gaussianDensity_joint
-- name    : CVQKD.VirtualSymmetry.integrable_gaussianDensity_joint
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:01.107653+00:00
-- url     : https://prove2.me/theorems/bd42dd78-0826-5c84-a230-03b8345eb115
-- title:
--   integrable gaussian Density joint (VirtualSymmetry.GaussianLaw)
-- statement:
--   In the `CVQKD.VirtualSymmetry.GaussianLaw` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.VirtualSymmetry.integrable_gaussianDensity_joint`) establishes the following result: Joint integrability follows from fiber normalization, with no lower bound on the positive, component-dependent Gaussian scale.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 2 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.VirtualSymmetry.integrable_gaussianDensity_joint` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.VirtualSymmetry.integrable_gaussianDensity_joint (n : ℕ) {s : L → ℝ} (hsm : Measurable s) (hs : ∀ᵐ l ∂μ, 0 < s l) : Integrable (fun p : L × Outcome n => gaussianDensity n (s p.1) p.2) (μ.prod volume)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/VirtualSymmetry/GaussianLaw.lean#L86-L100

import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The normalized isotropic classical Gaussian law, in ordinary 2n-dimensional
real/imaginary Lebesgue volume. The scale may approach zero without a uniform bound. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory
open CVQKD
open CVQKD.VirtualSymmetry
variable {L : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]

theorem CVQKD.VirtualSymmetry.integrable_gaussianDensity_joint (n : ℕ) {s : L → ℝ}
    (hsm : Measurable s) (hs : ∀ᵐ l ∂μ, 0 < s l) :
    Integrable (fun p : L × Outcome n => gaussianDensity n (s p.1) p.2) (μ.prod volume) := by sorry
