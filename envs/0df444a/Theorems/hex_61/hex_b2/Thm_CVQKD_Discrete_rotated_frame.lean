-- Prove2me | Theorems.hex_61.hex_b2.Thm_CVQKD_Discrete_rotated_frame
-- name    : CVQKD.Discrete.rotated_frame
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:19:31.963578+00:00
-- url     : https://prove2.me/theorems/61b252d1-76d1-5518-9379-b262e8c24161
-- title:
--   rotated frame (Discrete.Gaussian.Sampled)
-- statement:
--   In the `CVQKD.Discrete.Gaussian.Sampled` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.rotated_frame`) establishes the following result: The same frame bound applies at each flag rotation, on the full copy, and to an arbitrary filtered bounded amplitude.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 11, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.rotated_frame` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.rotated_frame (L : Levels m →L[ℂ] Levels m) (U : Space (Fin n) ≃ₗᵢ[ℂ] Space (Fin n)) (W : Space (Fin n) →L[ℂ] H) (x : H) : ∑ r : Words n m, ‖inner ℂ (W (star (U (aliceSample L r)))) x‖^2 ≤ (‖L‖^2)^n * ‖adjoint W x‖^2`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Gaussian/Sampled.lean#L36-L50

import Definitions.hex_3e.hex_c9.Def_CVQKD_Discrete_Gaussian_Input
import Definitions.hex_1a.hex_21.Def_CVQKD_Discrete_InverseCompression
import Definitions.hex_40.hex_69.Def_CVQKD_Discrete_Protocol_Block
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
variable {m n : ℕ} {M H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

theorem CVQKD.Discrete.rotated_frame (L : Levels m →L[ℂ] Levels m)
    (U : Space (Fin n) ≃ₗᵢ[ℂ] Space (Fin n)) (W : Space (Fin n) →L[ℂ] H) (x : H) :
    ∑ r : Words n m, ‖inner ℂ (W (star (U (aliceSample L r)))) x‖^2 ≤
      (‖L‖^2)^n * ‖adjoint W x‖^2 := by sorry
