-- Prove2me | Theorems.hex_5e.hex_3c.Thm_CVQKD_Discrete_complete_spectral
-- name    : CVQKD.Discrete.complete_spectral
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:20:07.331199+00:00
-- url     : https://prove2.me/theorems/5e3cfdd3-bcee-5551-a8c8-c863e1132a09
-- title:
--   complete spectral (Discrete.Moment.Completion)
-- statement:
--   In the `CVQKD.Discrete.Moment.Completion` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.complete_spectral`) establishes the following result: Complete a positive spectral family to a Hilbert basis. The extra vectors are annihilated by the original operator, even if its positive eigenvalues accumulate at zero.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 5 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.complete_spectral` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.complete_spectral {ρ : HermitianTC H} (p : I → ℝ) (u : I → H) (hu : Orthonormal ℂ u) (ht : HasSum (fun i => p i • rankOneHermitian (u i)) ρ) : ∃ (B : Set H) (b : HilbertBasis B ℂ H) (k : I → B), Function.Injective k ∧ (∀ i, b (k i) = u i) ∧ ∀ r, r ∉ Set.range k → operator ρ (b r) = 0`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Moment/Completion.lean#L15-L34

import Definitions.hex_0c.hex_45.Def_CVQKD_Components_FiniteCopySpectra
import Definitions.hex_19.hex_0c.Def_CVQKD_Discrete_Gaussian_Recovered
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory Filter TopologicalSpace InnerProductSpace ContinuousLinearMap
open CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Components CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Operator CVQKD.Resolution
open CVQKD
open CVQKD.Discrete
variable {I J : Type*} {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G]
  [CompleteSpace G] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem CVQKD.Discrete.complete_spectral {ρ : HermitianTC H} (p : I → ℝ) (u : I → H)
    (hu : Orthonormal ℂ u) (ht : HasSum (fun i => p i • rankOneHermitian (u i)) ρ) :
    ∃ (B : Set H) (b : HilbertBasis B ℂ H) (k : I → B),
      Function.Injective k ∧ (∀ i, b (k i) = u i) ∧
        ∀ r, r ∉ Set.range k → operator ρ (b r) = 0 := by sorry
