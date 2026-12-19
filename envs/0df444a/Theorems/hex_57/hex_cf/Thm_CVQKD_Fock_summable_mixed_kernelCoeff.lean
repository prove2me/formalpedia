-- Prove2me | Theorems.hex_57.hex_cf.Thm_CVQKD_Fock_summable_mixed_kernelCoeff
-- name    : CVQKD.Fock.summable_mixed_kernelCoeff
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:00.994413+00:00
-- url     : https://prove2.me/theorems/57cfdf70-dbe3-53a8-90b9-2a70ed7d0fce
-- title:
--   summable mixed kernel Coeff (Fock.Coherent)
-- statement:
--   In the `CVQKD.Fock.Coherent` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Fock.summable_mixed_kernelCoeff`) establishes the following result: Convergence of the mixed scalar kernel follows from the two actual Fock vectors.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 7 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Fock.summable_mixed_kernelCoeff` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Fock.summable_mixed_kernelCoeff (n : ℕ) (hn : 0 < n) (A B : ParameterMatrix) (hA : (1 - A * A.conjTranspose).PosDef) (hB : (1 - B * B.conjTranspose).PosDef) : Summable (kernelCoeff n (A.conjTranspose * B).trace (A.conjTranspose * B).det)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Fock/Coherent.lean#L201-L214

import Definitions.hex_0b.hex_19.Def_CVQKD_Fock_Coherent
import Definitions.hex_ce.hex_d6.Def_CVQKD_Fock_FiniteKernel
import Definitions.hex_e8.hex_5c.Def_CVQKD_Fock_KernelEvaluation
import Definitions.hex_43.hex_a5.Def_CVQKD_Fock_KernelSeries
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

theorem CVQKD.Fock.summable_mixed_kernelCoeff (n : ℕ) (hn : 0 < n)
    (A B : ParameterMatrix) (hA : (1 - A * A.conjTranspose).PosDef)
    (hB : (1 - B * B.conjTranspose).PosDef) :
    Summable (kernelCoeff n (A.conjTranspose * B).trace (A.conjTranspose * B).det) := by sorry
