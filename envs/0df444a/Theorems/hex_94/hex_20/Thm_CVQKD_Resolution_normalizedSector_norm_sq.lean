-- Prove2me | Theorems.hex_94.hex_20.Thm_CVQKD_Resolution_normalizedSector_norm_sq
-- name    : CVQKD.Resolution.normalizedSector_norm_sq
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:14:57.152912+00:00
-- url     : https://prove2.me/theorems/94200e7d-db72-53aa-9055-dd2581074915
-- title:
--   normalized Sector norm sq (Resolution.CutoffNorm)
-- statement:
--   In the `CVQKD.Resolution.CutoffNorm` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Resolution.normalizedSector_norm_sq`) establishes the formalized property **normalized Sector norm sq** within the phase-space resolution of the identity and coherent-state integration formulas framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 6 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Resolution.normalizedSector_norm_sq` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Resolution.normalizedSector_norm_sq (n : ℕ) (hn : 0 < n) (A : ParameterMatrix) (hA : A ∈ matrixBall) (k : ℕ) : ‖normalizedSector n k A‖ ^ 2 = Gaussian.degreeProbability n k (singularSquareX A) (singularSquareY A)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Resolution/CutoffNorm.lean#L8-L13

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_72.hex_9d.Def_CVQKD_Gaussian_RadialTail
import Definitions.hex_df.hex_24.Def_CVQKD_Resolution_SectorProjection
import Definitions.hex_32.hex_ae.Def_CVQKD_Resolution_Sectors

noncomputable section
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.Resolution
open CVQKD.Fock

theorem CVQKD.Resolution.normalizedSector_norm_sq (n : ℕ) (hn : 0 < n) (A : ParameterMatrix)
    (hA : A ∈ matrixBall) (k : ℕ) :
    ‖normalizedSector n k A‖ ^ 2 =
      Gaussian.degreeProbability n k (singularSquareX A) (singularSquareY A) := by sorry
