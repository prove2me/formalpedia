-- Prove2me | Theorems.hex_9a.hex_40.Thm_CVQKD_Discrete_frame_mass
-- name    : CVQKD.Discrete.frame_mass
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:25:01.478473+00:00
-- url     : https://prove2.me/theorems/9a40ee99-26ca-5862-a755-67441177f300
-- title:
--   frame mass (Discrete.Assembly.Mass)
-- statement:
--   In the `CVQKD.Discrete.Assembly.Mass` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.frame_mass`) establishes the following result: Use a fixed basis on the domain and a fixed basis on the copy. Neither is required to diagonalize a state.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 12, importing 5 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.frame_mass` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.frame_mass (d : HilbertBasis I ℂ (Space (Fin n))) (L : Levels m →L[ℂ] Levels m) (U : Space (Fin n) ≃ₗᵢ[ℂ] Space (Fin n)) (A : Space (Fin n) →L[ℂ] H) : (∑ r : Words n m, mass (A (star (U (aliceSample L r))))) ≤ ENNReal.ofReal ((‖L‖^2)^n) * ∑' i, mass (A (d i))`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Assembly/Mass.lean#L19-L39

import Definitions.hex_e3.hex_c8.Def_CVQKD_Discrete_Assembly_Emission
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
import Definitions.hex_2f.hex_19.Def_CVQKD_Discrete_Recovery_Spectator
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation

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
open CVQKD.Invariant CVQKD.Parallel.Reconciliation
variable {E X : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [MeasurableSpace X] {μ : Measure X} [Fintype J] {n m l : ℕ}

theorem CVQKD.Discrete.frame_mass (d : HilbertBasis I ℂ (Space (Fin n))) (L : Levels m →L[ℂ] Levels m)
    (U : Space (Fin n) ≃ₗᵢ[ℂ] Space (Fin n)) (A : Space (Fin n) →L[ℂ] H) :
    (∑ r : Words n m, mass (A (star (U (aliceSample L r))))) ≤
      ENNReal.ofReal ((‖L‖^2)^n) * ∑' i, mass (A (d i)) := by sorry
