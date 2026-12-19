-- Prove2me | Theorems.hex_6d.hex_ec.Thm_CVQKD_Components_gaussianDensity_record_product
-- name    : CVQKD.Components.gaussianDensity_record_product
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:32:45.679001+00:00
-- url     : https://prove2.me/theorems/6dec7e5a-d855-50b6-8d16-002ded9fda5c
-- title:
--   gaussian Density record product (Components.FiniteCopyOptical)
-- statement:
--   In the `CVQKD.Components.FiniteCopyOptical` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.gaussianDensity_record_product`) establishes the formalized property **gaussian Density record product** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: Optical coefficient products and the exact positive Bob normalization. All products refer to comparison components and retain the conjugated record.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 5 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.gaussianDensity_record_product` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.gaussianDensity_record_product (n : ℕ) (s : ℝ) (y : Outcome n) : gaussianDensity n s y = ∏ i, gaussianDensity 1 s (recordCopy n y i)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/FiniteCopyOptical.lean#L43-L45

import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_de.hex_ac.Def_CVQKD_VirtualSymmetry_GaussianLaw
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Optical coefficient products and the exact positive Bob normalization.
All products refer to comparison components and retain the conjugated record. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem CVQKD.Components.gaussianDensity_record_product (n : ℕ) (s : ℝ) (y : Outcome n) :
    gaussianDensity n s y = ∏ i, gaussianDensity 1 s (recordCopy n y i) := by sorry
