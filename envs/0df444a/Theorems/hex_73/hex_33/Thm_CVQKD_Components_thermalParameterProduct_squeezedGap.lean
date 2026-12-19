-- Prove2me | Theorems.hex_73.hex_33.Thm_CVQKD_Components_thermalParameterProduct_squeezedGap
-- name    : CVQKD.Components.thermalParameterProduct_squeezedGap
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:57.117504+00:00
-- url     : https://prove2.me/theorems/7333997c-74a8-58d8-bf19-f36ad908a0d9
-- title:
--   thermal Parameter Product squeezed Gap (Components.SqueezingParameters)
-- statement:
--   In the `CVQKD.Components.SqueezingParameters` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.thermalParameterProduct_squeezedGap`) establishes the formalized property **thermal Parameter Product squeezed Gap** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: Exact algebra for the prescribed, unsorted symplectic parameters. No division by correlation, squeezing, a thermal ratio or a spectral gap.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 5 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.thermalParameterProduct_squeezedGap` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.thermalParameterProduct_squeezedGap (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : thermalParameterProduct Λ * squeezedThermalGap (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ) (unconditionalSqueezing Λ) = 4 * covarianceDeterminant Λ * (1 - ‖unconditionalSqueezing Λ‖ ^ 2)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/SqueezingParameters.lean#L212-L234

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

theorem CVQKD.Components.thermalParameterProduct_squeezedGap (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    thermalParameterProduct Λ * squeezedThermalGap (unconditionalFirstRatio Λ)
      (unconditionalSecondRatio Λ) (unconditionalSqueezing Λ) =
      4 * covarianceDeterminant Λ * (1 - ‖unconditionalSqueezing Λ‖ ^ 2) := by sorry
