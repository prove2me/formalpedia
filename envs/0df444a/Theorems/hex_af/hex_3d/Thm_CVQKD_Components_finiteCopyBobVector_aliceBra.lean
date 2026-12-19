-- Prove2me | Theorems.hex_af.hex_3d.Thm_CVQKD_Components_finiteCopyBobVector_aliceBra
-- name    : CVQKD.Components.finiteCopyBobVector_aliceBra
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:06.65673+00:00
-- url     : https://prove2.me/theorems/af3dab2a-3181-568e-85bb-0faca98a53d1
-- title:
--   finite Copy Bob Vector alice Bra (Components.FiniteCopyBobTensor)
-- statement:
--   In the `CVQKD.Components.FiniteCopyBobTensor` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.finiteCopyBobVector_aliceBra`) establishes the formalized property **finite Copy Bob Vector alice Bra** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: The actual finite-copy Bob/Alice/Eve regrouping and partial optical bra. All three occupation registers are full countable Hilbert spaces.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 12 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.finiteCopyBobVector_aliceBra` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.finiteCopyBobVector_aliceBra (Λ : ParameterMatrix) (x y : Outcome n) : eveBra (opticalCoherent x) (finiteCopyBobVector n Λ y) = retainedVector n Λ (x,y)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/FiniteCopyBobTensor.lean#L116-L119

import Definitions.hex_b8.hex_11.Def_CVQKD_Components_Definitions
import Definitions.hex_17.hex_3b.Def_CVQKD_Components_FiniteCopyBobTensor
import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_7e.hex_81.Def_CVQKD_Fock_Spectrum
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! The actual finite-copy Bob/Alice/Eve regrouping and partial optical bra.
All three occupation registers are full countable Hilbert spaces. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open CVQKD
open CVQKD.Components
variable (n : ℕ)
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem CVQKD.Components.finiteCopyBobVector_aliceBra (Λ : ParameterMatrix) (x y : Outcome n) :
    eveBra (opticalCoherent x) (finiteCopyBobVector n Λ y) = retainedVector n Λ (x,y) := by sorry
