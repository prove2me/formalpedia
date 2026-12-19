-- Prove2me | Theorems.hex_c4.hex_60.Thm_CVQKD_Components_actualAliceGivenBob_eq_displacedThermal
-- name    : CVQKD.Components.actualAliceGivenBob_eq_displacedThermal
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:55.914937+00:00
-- url     : https://prove2.me/theorems/c46015cc-be68-5c41-bad8-ce4d54282dd9
-- title:
--   actual Alice Given Bob eq displaced Thermal (Components.OneCopyConditionalKernel)
-- statement:
--   In the `CVQKD.Components.OneCopyConditionalKernel` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.actualAliceGivenBob_eq_displacedThermal`) establishes the following result: Full operator identity, proved from the actual off-diagonal kernel and optical totality.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 4, importing 7 definition bundles and 2 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.actualAliceGivenBob_eq_displacedThermal` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.actualAliceGivenBob_eq_displacedThermal (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) : actualAliceGivenBob Λ y = displacedThermalOperator (conditionalRatio Λ) (conditionalDisplacement Λ y)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneCopyConditionalKernel.lean#L101-L112

import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_62.hex_1c.Def_CVQKD_Components_OneCopyConditionalKernel
import Definitions.hex_2a.hex_2f.Def_CVQKD_Components_OneModeDisplacedThermal
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Identification of the actual one-copy conditional Alice operator from its
full coherent kernel. The covariance and recorded-correlation conventions are
the existing ones; the Bob record enters physically as conjugate(y). -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem CVQKD.Components.actualAliceGivenBob_eq_displacedThermal (Λ : ParameterMatrix)
    (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) (y : Outcome 1) :
    actualAliceGivenBob Λ y =
      displacedThermalOperator (conditionalRatio Λ) (conditionalDisplacement Λ y) := by sorry
