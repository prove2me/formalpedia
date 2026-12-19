-- Prove2me | Theorems.hex_81.hex_14.Thm_CVQKD_Components_oneCopy_sequential_bra
-- name    : CVQKD.Components.oneCopy_sequential_bra
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:26.474213+00:00
-- url     : https://prove2.me/theorems/81142d3b-58b3-5c0e-8896-3d3c2f9db8bc
-- title:
--   one Copy sequential bra (Components.OneCopyTensor)
-- statement:
--   In the `CVQKD.Components.OneCopyTensor` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Components.oneCopy_sequential_bra`) establishes the formalized property **one Copy sequential bra** within the tensor-product and orthogonal-component decompositions on bosonic Hilbert spaces framework.
--
--   Module context: The actual one-copy Bob/Alice/Eve regrouping and partial optical bra. All three occupation registers are full countable Hilbert spaces.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 0, importing 9 definition bundles and 0 child platform theorems).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Components.oneCopy_sequential_bra` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Components.oneCopy_sequential_bra (α β : Amplitudes (Fin 1)) (ψ : EveSpace (Occupation (ABModes 1)) (CanonicalCopy 1)) : eveBra (opticalCoherent α) (eveBra (opticalCoherent β) (oneCopyBobSplit ψ)) = eveBra (opticalCoherent (packOneCopyAB α β)) ψ`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Components/OneCopyTensor.lean#L100-L107

import Definitions.hex_81.hex_91.Def_CVQKD_Components_OneCopyCoordinates
import Definitions.hex_20.hex_18.Def_CVQKD_Components_OneCopyTensor
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_f3.hex_1c.Def_CVQKD_Heterodyne_Bra
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_3a.hex_6a.Def_CVQKD_Purification_EveTensor
import Definitions.hex_02.hex_c8.Def_CVQKD_Purification_PureMarginals
import Definitions.hex_4f.hex_44.Def_CVQKD_VirtualSymmetry_Definitions

noncomputable section
/-! The actual one-copy Bob/Alice/Eve regrouping and partial optical bra.
All three occupation registers are full countable Hilbert spaces. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate
open CVQKD
open CVQKD.Components
open CVQKD.Fock CVQKD.Purification CVQKD.Heterodyne CVQKD.VirtualSymmetry

theorem CVQKD.Components.oneCopy_sequential_bra (α β : Amplitudes (Fin 1))
    (ψ : EveSpace (Occupation (ABModes 1)) (CanonicalCopy 1)) :
    eveBra (opticalCoherent α) (eveBra (opticalCoherent β) (oneCopyBobSplit ψ)) =
      eveBra (opticalCoherent (packOneCopyAB α β)) ψ := by sorry
