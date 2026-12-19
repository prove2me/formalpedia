-- Prove2me | Theorems.hex_d6.hex_15.Thm_CVQKD_Components_oneCopyEveColumn_gram
-- name    : CVQKD.Components.oneCopyEveColumn_gram
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:34:06.949004+00:00
-- url     : https://prove2.me/theorems/d615c6a7-48c8-5a0e-8649-a6b3ea875008
-- title:
--   one Copy Eve Column gram (Components.OneCopyConditionalSpectrum)
-- statement:
--   In the `CVQKD.Components.OneCopyConditionalSpectrum` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.oneCopyEveColumn_gram`) establishes the formalized property **one Copy Eve Column gram** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: The actual Bob-conditioned one-copy Eve spectrum, transferred through the countable columns of the actual normalized pure AE vector. Zero-weight columns are removed before normalization. No equality of full kernel multiplicities or unitary equivalence of the Alice and Eve spaces is asserted.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 5, importing 10 definition bundles and 3 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.oneCopyEveColumn_gram` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.oneCopyEveColumn_gram (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) (j k : ℕ) : inner ℂ (oneCopyEveColumn Λ y j) (oneCopyEveColumn Λ y k) = if j = k then (thermalWeight (conditionalRatio Λ) j : ℂ) else 0`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneCopyConditionalSpectrum.lean#L19-L32

import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_1a.hex_30.Def_CVQKD_Components_OneCopyConditionalSpectrum
import Definitions.hex_b2.hex_4c.Def_CVQKD_Components_OneModeThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The actual Bob-conditioned one-copy Eve spectrum, transferred through the
countable columns of the actual normalized pure AE vector. Zero-weight columns
are removed before normalization. No equality of full kernel multiplicities
or unitary equivalence of the Alice and Eve spaces is asserted. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem CVQKD.Components.oneCopyEveColumn_gram (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) (j k : ℕ) :
    inner ℂ (oneCopyEveColumn Λ y j) (oneCopyEveColumn Λ y k) =
      if j = k then (thermalWeight (conditionalRatio Λ) j : ℂ) else 0 := by sorry
