-- Prove2me | Theorems.hex_9e.hex_3b.Thm_CVQKD_Components_actualABMarginal_squeezedBasis_eigen
-- name    : CVQKD.Components.actualABMarginal_squeezedBasis_eigen
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:52.011307+00:00
-- url     : https://prove2.me/theorems/9e3b41b1-5b1b-56ec-aa0c-6baed8872e5f
-- title:
--   actual ABMarginal squeezed Basis eigen (Components.ActualABNormalForm)
-- statement:
--   In the `CVQKD.Components.ActualABNormalForm` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.actualABMarginal_squeezedBasis_eigen`) establishes the formalized property **actual ABMarginal squeezed Basis eigen** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: The actual full honest AB marginal equals the prescribed squeezed thermal operator. Equality is obtained from every off-diagonal coherent matrix element.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 5, importing 9 definition bundles and 7 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.actualABMarginal_squeezedBasis_eigen` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.actualABMarginal_squeezedBasis_eigen (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (k : ℕ × ℕ) : operator (actualABMarginal Λ) (squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ) (twoModeBasis k)) = (twoModeThermalWeight (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ) k : ℂ) • squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_...`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/ActualABNormalForm.lean#L40-L55

import Definitions.hex_e6.hex_ad.Def_CVQKD_Components_ActualABKernel
import Definitions.hex_e7.hex_b8.Def_CVQKD_Components_Squeezing
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_8a.hex_25.Def_CVQKD_Components_TwoModeSpace
import Definitions.hex_b1.hex_f2.Def_CVQKD_Components_TwoModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
/-! The actual full honest AB marginal equals the prescribed squeezed thermal
operator. Equality is obtained from every off-diagonal coherent matrix element. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem CVQKD.Components.actualABMarginal_squeezedBasis_eigen (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (k : ℕ × ℕ) :
    operator (actualABMarginal Λ)
      (squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ) (twoModeBasis k)) =
      (twoModeThermalWeight (unconditionalFirstRatio Λ) (unconditionalSecondRatio Λ) k : ℂ) •
        squeezing (unconditionalSqueezing Λ) (unconditionalSqueezing_norm_lt_one Λ hΛ) (twoModeBasis k) := by sorry
