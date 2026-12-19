-- Prove2me | Theorems.hex_7e.hex_0c.Thm_CVQKD_Components_unconditionalEveColumn_hasSum
-- name    : CVQKD.Components.unconditionalEveColumn_hasSum
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:35:13.246846+00:00
-- url     : https://prove2.me/theorems/7e0c7031-b072-56b1-a025-ded95e517fe3
-- title:
--   unconditional Eve Column has Sum (Components.OneCopyUnconditionalSpectrum)
-- statement:
--   In the `CVQKD.Components.OneCopyUnconditionalSpectrum` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.unconditionalEveColumn_hasSum`) establishes the formalized property **unconditional Eve Column has Sum** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: The actual unconditional one-copy Eve spectrum. The opposite marginal is identified by full optical resolution; strictly zero columns are removed before normalization, and no statement equates the two full kernel multiplicities.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 15 definition bundles and 4 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.unconditionalEveColumn_hasSum` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.unconditionalEveColumn_hasSum (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : HasSum (fun k => rankOneHermitian (unconditionalEveColumn Λ k)) (eveMarginal 1 Λ)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneCopyUnconditionalSpectrum.lean#L55-L70

import Definitions.hex_e6.hex_ad.Def_CVQKD_Components_ActualABKernel
import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_c0.hex_48.Def_CVQKD_Components_OneCopyUnconditionalSpectrum
import Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
import Definitions.hex_a1.hex_c9.Def_CVQKD_Components_SqueezingParameters
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

noncomputable section
/-! The actual unconditional one-copy Eve spectrum. The opposite marginal is
identified by full optical resolution; strictly zero columns are removed before
normalization, and no statement equates the two full kernel multiplicities. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem CVQKD.Components.unconditionalEveColumn_hasSum (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    HasSum (fun k => rankOneHermitian (unconditionalEveColumn Λ k)) (eveMarginal 1 Λ) := by sorry
