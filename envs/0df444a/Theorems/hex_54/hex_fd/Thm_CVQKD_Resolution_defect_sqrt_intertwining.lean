-- Prove2me | Theorems.hex_54.hex_fd.Thm_CVQKD_Resolution_defect_sqrt_intertwining
-- name    : CVQKD.Resolution.defect_sqrt_intertwining
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:13:59.765294+00:00
-- url     : https://prove2.me/theorems/54fdd8b3-bb03-5cd1-845c-5337a7e01e49
-- title:
--   defect sqrt intertwining (Resolution.FunctionalCalculus)
-- statement:
--   In the `CVQKD.Resolution.FunctionalCalculus` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.defect_sqrt_intertwining`) establishes the formalized property **defect sqrt intertwining** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 1 definition bundle and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.defect_sqrt_intertwining` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.defect_sqrt_intertwining (A : ParameterMatrix) (hX : (1 - A * A.conjTranspose).PosSemidef) (hY : (1 - A.conjTranspose * A).PosSemidef) : CFC.sqrt (1 - A * A.conjTranspose) * A = A * CFC.sqrt (1 - A.conjTranspose * A)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/FunctionalCalculus.lean#L60-L66

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Lagrange

noncomputable section
open Matrix Polynomial
open scoped ComplexOrder MatrixOrder
open CVQKD
open CVQKD.Fock

theorem CVQKD.Resolution.defect_sqrt_intertwining (A : ParameterMatrix)
    (hX : (1 - A * A.conjTranspose).PosSemidef)
    (hY : (1 - A.conjTranspose * A).PosSemidef) :
    CFC.sqrt (1 - A * A.conjTranspose) * A =
      A * CFC.sqrt (1 - A.conjTranspose * A) := by sorry
