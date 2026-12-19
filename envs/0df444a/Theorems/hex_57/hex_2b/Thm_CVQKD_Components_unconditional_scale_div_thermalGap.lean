-- Prove2me | Theorems.hex_57.hex_2b.Thm_CVQKD_Components_unconditional_scale_div_thermalGap
-- name    : CVQKD.Components.unconditional_scale_div_thermalGap
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:43.654498+00:00
-- url     : https://prove2.me/theorems/572b8693-fee7-5413-95b1-85676726e6ce
-- title:
--   unconditional scale div thermal Gap (Components.SqueezingParameters)
-- statement:
--   In the `CVQKD.Components.SqueezingParameters` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.unconditional_scale_div_thermalGap`) establishes the formalized property **unconditional scale div thermal Gap** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: Exact algebra for the prescribed, unsorted symplectic parameters. No division by correlation, squeezing, a thermal ratio or a spectral gap.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 5 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.unconditional_scale_div_thermalGap` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.unconditional_scale_div_thermalGap (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : (1 - ‖unconditionalSqueezing Λ‖ ^ 2) / squeezedThermalGap (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ) (unconditionalSqueezing Λ) = thermalParameterProduct Λ / (4 * covarianceDeterminant Λ)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/SqueezingParameters.lean#L244-L251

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

theorem CVQKD.Components.unconditional_scale_div_thermalGap (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    (1 - ‖unconditionalSqueezing Λ‖ ^ 2) /
      squeezedThermalGap (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ)
        (unconditionalSqueezing Λ) = thermalParameterProduct Λ / (4 * covarianceDeterminant Λ) := by sorry
