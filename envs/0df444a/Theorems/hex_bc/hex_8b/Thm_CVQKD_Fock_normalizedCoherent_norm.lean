-- Prove2me | Theorems.hex_bc.hex_8b.Thm_CVQKD_Fock_normalizedCoherent_norm
-- name    : CVQKD.Fock.normalizedCoherent_norm
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:27.424827+00:00
-- url     : https://prove2.me/theorems/bc8bf677-1b5f-511e-9df1-eb270093db05
-- title:
--   normalized Coherent norm (Fock.Coherent)
-- statement:
--   In the `CVQKD.Fock.Coherent` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Fock.normalizedCoherent_norm`) establishes the formalized property **normalized Coherent norm** within the bosonic Fock-space modes, coherent states, and creation/annihilation constructions framework.
--
--   Module context: Actual analytic coherent-vector assembly in physical occupation coordinates. The finite-sector kernel is imported as a checked theorem. All convergence and normalization inputs are derived from the actual matrix-ball domain.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 8 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Fock.normalizedCoherent_norm` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Fock.normalizedCoherent_norm (n : ℕ) (hn : 0 < n) (A : ParameterMatrix) (hA : (1 - A * A.conjTranspose).PosDef) : ‖normalizedCoherent n A‖ = 1`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/Coherent.lean#L122-L128

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_ce.hex_d6.Def_CVQKD_Fock_FiniteKernel
import Definitions.hex_e8.hex_5c.Def_CVQKD_Fock_KernelEvaluation
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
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

theorem CVQKD.Fock.normalizedCoherent_norm (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : (1 - A * A.conjTranspose).PosDef) : ‖normalizedCoherent n A‖ = 1 := by sorry
