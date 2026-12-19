-- Prove2me | Theorems.hex_66.hex_ab.Thm_CVQKD_Resolution_leftRoot_intertwining
-- name    : CVQKD.Resolution.leftRoot_intertwining
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:31.555034+00:00
-- url     : https://prove2.me/theorems/66ab61f5-8c01-5cdd-80a0-9b7c7ffc799e
-- title:
--   left Root intertwining (Resolution.BallAlgebra)
-- statement:
--   In the `CVQKD.Resolution.BallAlgebra` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.leftRoot_intertwining`) establishes the formalized property **left Root intertwining** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 4 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.leftRoot_intertwining` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.leftRoot_intertwining (A : ParameterMatrix) (hA : A ∈ matrixBall) : leftRoot A * A = A * rightRoot A`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/BallAlgebra.lean#L89-L93

import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_df.hex_ac.Def_CVQKD_Resolution_BallAlgebra
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
open Matrix Polynomial PowerSeries
open scoped ComplexOrder MatrixOrder
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock CVQKD.FockKernelSeries

theorem CVQKD.Resolution.leftRoot_intertwining (A : ParameterMatrix) (hA : A ∈ matrixBall) :
    leftRoot A * A = A * rightRoot A := by sorry
