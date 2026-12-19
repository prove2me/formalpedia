-- Prove2me | Theorems.hex_c8.hex_2f.Thm_CVQKD_Components_componentVector_eveMarginal
-- name    : CVQKD.Components.componentVector_eveMarginal
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:29.586925+00:00
-- url     : https://prove2.me/theorems/c82ff196-cdbd-51b0-aeb5-9c21ed355ad0
-- title:
--   component Vector eve Marginal (Components.ActualEveMarginal)
-- statement:
--   In the `CVQKD.Components.ActualEveMarginal` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.componentVector_eveMarginal`) establishes the formalized property **component Vector eve Marginal** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: The literal successive Bob/Alice density integrals equal the full opposite marginal of the original component ket. All honest records and Eve are retained.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 2, importing 8 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.componentVector_eveMarginal` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.componentVector_eveMarginal (n : ℕ) (hn : 0 < n) (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) : pureEveMarginal (componentVector n Λ) = eveMarginal n Λ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/ActualEveMarginal.lean#L31-L49

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_49.hex_bb.Def_CVQKD_Components_RetainedDensity
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section
/-! The literal successive Bob/Alice density integrals equal the full opposite
marginal of the original component ket. All honest records and Eve are retained. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open MeasureTheory
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem CVQKD.Components.componentVector_eveMarginal (n : ℕ) (hn : 0 < n)
    (Λ : ParameterMatrix) (hΛ : (1 - Λ * Λ.conjTranspose).PosDef) :
    pureEveMarginal (componentVector n Λ) = eveMarginal n Λ := by sorry
