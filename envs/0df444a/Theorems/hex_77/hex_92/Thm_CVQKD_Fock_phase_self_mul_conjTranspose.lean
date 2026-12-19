-- Prove2me | Theorems.hex_77.hex_92.Thm_CVQKD_Fock_phase_self_mul_conjTranspose
-- name    : CVQKD.Fock.phase_self_mul_conjTranspose
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:01.017295+00:00
-- url     : https://prove2.me/theorems/7792ffb8-677a-58b2-9f73-eda70287f291
-- title:
--   phase self mul conj Transpose (Fock.Coherent)
-- statement:
--   In the `CVQKD.Fock.Coherent` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Fock.phase_self_mul_conjTranspose`) establishes the following result: Unit phases fix the physical Gram operator.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 6 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Fock.phase_self_mul_conjTranspose` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Fock.phase_self_mul_conjTranspose (A : ParameterMatrix) (z : ℂ) (hz : ‖z‖ = 1) : (z • A) * (z • A).conjTranspose = A * A.conjTranspose`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/Coherent.lean#L249-L257

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_ce.hex_d6.Def_CVQKD_Fock_FiniteKernel
import Definitions.hex_e8.hex_5c.Def_CVQKD_Fock_KernelEvaluation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_b6.hex_e1.Def_CVQKD_Fock_Summability
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail

noncomputable section
/-! Actual analytic coherent-vector assembly in physical occupation coordinates.
The finite-sector kernel is imported as a checked theorem. All convergence and
normalization inputs are derived from the actual matrix-ball domain. -/
open scoped BigOperators ComplexOrder Topology
open Matrix Filter
open CVQKD
open CVQKD.Fock
open CVQKD.FockKernelSeries

theorem CVQKD.Fock.phase_self_mul_conjTranspose (A : ParameterMatrix) (z : ℂ) (hz : ‖z‖ = 1) :
    (z • A) * (z • A).conjTranspose = A * A.conjTranspose := by sorry
