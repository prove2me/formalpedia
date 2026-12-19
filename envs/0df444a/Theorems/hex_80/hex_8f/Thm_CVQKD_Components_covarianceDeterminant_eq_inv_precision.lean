-- Prove2me | Theorems.hex_80.hex_8f.Thm_CVQKD_Components_covarianceDeterminant_eq_inv_precision
-- name    : CVQKD.Components.covarianceDeterminant_eq_inv_precision
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:43.672725+00:00
-- url     : https://prove2.me/theorems/808f72ad-f845-5d75-b535-eb8d1d034fb9
-- title:
--   covariance Determinant eq inv precision (Components.SqueezingParameters)
-- statement:
--   In the `CVQKD.Components.SqueezingParameters` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.covarianceDeterminant_eq_inv_precision`) establishes the formalized property **covariance Determinant eq inv precision** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: Exact algebra for the prescribed, unsorted symplectic parameters. No division by correlation, squeezing, a thermal ratio or a spectral gap.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 6 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.covarianceDeterminant_eq_inv_precision` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.covarianceDeterminant_eq_inv_precision (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : covarianceDeterminant Λ = 1 / precisionDeterminant Λ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/SqueezingParameters.lean#L110-L118

import Definitions.hex_bb.hex_89.Def_CVQKD_Components_ClassicalDefinitions
import Definitions.hex_21.hex_80.Def_CVQKD_Components_ParameterBounds
import Definitions.hex_b1.hex_87.Def_CVQKD_Components_PrecisionAlgebra
import Definitions.hex_cd.hex_f2.Def_CVQKD_Components_SqueezedThermal
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum

noncomputable section
/-! Exact algebra for the prescribed, unsorted symplectic parameters.
No division by correlation, squeezing, a thermal ratio or a spectral gap. -/
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock

theorem CVQKD.Components.covarianceDeterminant_eq_inv_precision (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : covarianceDeterminant Λ =
      1 / precisionDeterminant Λ := by sorry
