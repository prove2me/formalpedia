-- Prove2me | Theorems.hex_ba.hex_58.Thm_CVQKD_Discrete_marginal_support
-- name    : CVQKD.Discrete.marginal_support
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:18:48.606978+00:00
-- url     : https://prove2.me/theorems/ba58733b-3e36-5481-a249-56f4f9e36d84
-- title:
--   marginal support (Discrete.Matching.Support)
-- statement:
--   In the `CVQKD.Discrete.Matching.Support` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.marginal_support`) establishes the following result: Marginal support for the single filter. One exceptional null set works for every column, even for an outcome-dependent right eigenbasis.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 4 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.marginal_support` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.marginal_support [SeparableSpace H] [Countable I] (A : X → G →L[ℂ] H) {ρ : X → HermitianTC H} (hi : Integrable ρ μ) (hp : ∀ᵐ y ∂μ, Positive (ρ y)) (he : ∀ᵐ y ∂μ, operator (ρ y) = A y ∘L adjoint (A y)) {R : ℝ} (hR : 0 < R) (u : I → H) : ∀ᵐ y ∂μ, ∀ i, (R • operator (densityIntegral ρ μ)) (u i) = 0 → ∀ v : G, inner ℂ (u i) (A y v) = 0`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Matching/Support.lean#L46-L63

import Definitions.hex_8a.hex_d7.Def_CVQKD_Discrete_Matching_Leakage
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm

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
open InnerProductSpace ContinuousLinearMap
open scoped InnerProductSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace H] [CompleteSpace G]
variable {X I : Type*} [MeasurableSpace X] {μ : Measure X}

theorem CVQKD.Discrete.marginal_support [SeparableSpace H] [Countable I]
    (A : X → G →L[ℂ] H) {ρ : X → HermitianTC H} (hi : Integrable ρ μ)
    (hp : ∀ᵐ y ∂μ, Positive (ρ y))
    (he : ∀ᵐ y ∂μ, operator (ρ y) = A y ∘L adjoint (A y))
    {R : ℝ} (hR : 0 < R) (u : I → H) :
    ∀ᵐ y ∂μ, ∀ i, (R • operator (densityIntegral ρ μ)) (u i) = 0 →
      ∀ v : G, inner ℂ (u i) (A y v) = 0 := by sorry
