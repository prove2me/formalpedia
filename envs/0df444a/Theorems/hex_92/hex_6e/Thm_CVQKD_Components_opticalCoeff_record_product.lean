-- Prove2me | Theorems.hex_92.hex_6e.Thm_CVQKD_Components_opticalCoeff_record_product
-- name    : CVQKD.Components.opticalCoeff_record_product
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:40.033391+00:00
-- url     : https://prove2.me/theorems/926ec74c-c412-5823-856b-baf06fafce34
-- title:
--   optical Coeff record product (Components.FiniteCopyOptical)
-- statement:
--   In the `CVQKD.Components.FiniteCopyOptical` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.opticalCoeff_record_product`) establishes the formalized property **optical Coeff record product** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: Optical coefficient products and the exact positive Bob normalization. All products refer to comparison components and retain the conjugated record.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 6 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.opticalCoeff_record_product` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.opticalCoeff_record_product (n : ℕ) (x : Outcome n) (d : Occupation (Fin n)) : opticalCoeff x d = ∏ i, opticalCoeff (recordCopy n x i) (outcomeOccupationCopies n d i)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/FiniteCopyOptical.lean#L30-L35

import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Optical coefficient products and the exact positive Bob normalization.
All products refer to comparison components and retain the conjugated record. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem CVQKD.Components.opticalCoeff_record_product (n : ℕ) (x : Outcome n) (d : Occupation (Fin n)) :
    opticalCoeff x d = ∏ i, opticalCoeff (recordCopy n x i) (outcomeOccupationCopies n d i) := by sorry
