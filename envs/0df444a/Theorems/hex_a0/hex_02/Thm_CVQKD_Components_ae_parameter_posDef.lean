-- Prove2me | Theorems.hex_a0.hex_02.Thm_CVQKD_Components_ae_parameter_posDef
-- name    : CVQKD.Components.ae_parameter_posDef
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:50.900736+00:00
-- url     : https://prove2.me/theorems/a0027b01-fc4d-5cff-b2f1-29b3439cfdbd
-- title:
--   ae parameter pos Def (Components.MarginalFields)
-- statement:
--   In the `CVQKD.Components.MarginalFields` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.ae_parameter_posDef`) establishes the formalized property **ae parameter pos Def** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: Actual unrestricted Bob/Eve marginals, in the genuine trace norm. Single-component facts hold at every valid parameter and every record. Joint facts use the original normalized parameter measure for n at least 4.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 3, importing 6 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.ae_parameter_posDef` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.ae_parameter_posDef (n : ℕ) {η : ℝ} (hη1 : η < 1) : ∀ᵐ Λ ∂normalizedMeasure n η, (1 - Λ * Λ.conjTranspose).PosDef`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/MarginalFields.lean#L83-L85

import Definitions.hex_d1.hex_36.Def_CVQKD_Components_BobLaw
import Definitions.hex_e5.hex_18.Def_CVQKD_Components_MarginalFields
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_54.hex_13.Def_CVQKD_Operator_Definitions
import Definitions.hex_c0.hex_3f.Def_CVQKD_Resolution_Measure
import Definitions.hex_31.hex_8e.Def_CVQKD_TraceClass_PositiveFields

noncomputable section
/-! Actual unrestricted Bob/Eve marginals, in the genuine trace norm.
Single-component facts hold at every valid parameter and every record.
Joint facts use the original normalized parameter measure for n at least 4. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder CVQKD.Resolution
open MeasureTheory MeasureTheory.Measure Filter
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Heterodyne CVQKD.VirtualSymmetry CVQKD.Operator CVQKD.Resolution CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem CVQKD.Components.ae_parameter_posDef (n : ℕ) {η : ℝ} (hη1 : η < 1) :
    ∀ᵐ Λ ∂normalizedMeasure n η, (1 - Λ * Λ.conjTranspose).PosDef := by sorry
