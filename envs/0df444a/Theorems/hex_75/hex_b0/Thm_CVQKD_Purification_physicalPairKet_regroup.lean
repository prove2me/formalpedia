-- Prove2me | Theorems.hex_75.hex_b0.Thm_CVQKD_Purification_physicalPairKet_regroup
-- name    : CVQKD.Purification.physicalPairKet_regroup
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:41.785458+00:00
-- url     : https://prove2.me/theorems/75b0344e-7f7a-51be-b6c5-fd11571f4d92
-- title:
--   physical Pair Ket regroup (Purification.PhysicalEmbedding)
-- statement:
--   In the `CVQKD.Purification.PhysicalEmbedding` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Purification.physicalPairKet_regroup`) establishes the formalized property **physical Pair Ket regroup** within the purification, Haar twirling, and completely positive map constructions framework.
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 9 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Purification.physicalPairKet_regroup` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Purification.physicalPairKet_regroup (n K : ℕ) (a b : ABIndex n K) : modeRename (regroupABCopy n) (physicalPairKet n K (a,b)) = modeUnionTensorIsometry (occupationKet a.val ⊗ₜ[ℂ] occupationKet b.val)`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Purification/PhysicalEmbedding.lean#L71-L76

import Definitions.hex_45.hex_90.Def_CVQKD_Fock_CopyTensor
import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_25.hex_cc.Def_CVQKD_Fock_Tensor
import Definitions.hex_ff.hex_92.Def_CVQKD_Invariant_ModeRegrouping
import Definitions.hex_ef.hex_99.Def_CVQKD_Invariant_PhysicalInterfaces
import Definitions.hex_a2.hex_f8.Def_CVQKD_Purification_ABAction
import Definitions.hex_97.hex_09.Def_CVQKD_Purification_PhysicalEmbedding
import Definitions.hex_89.hex_a1.Def_CVQKD_Purification_Vectorization

noncomputable section
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical TensorProduct
open CVQKD
open CVQKD.Purification
open CVQKD.Fock CVQKD.Invariant CVQKD.Resolution

theorem CVQKD.Purification.physicalPairKet_regroup (n K : ℕ) (a b : ABIndex n K) :
    modeRename (regroupABCopy n) (physicalPairKet n K (a,b)) =
      modeUnionTensorIsometry (occupationKet a.val ⊗ₜ[ℂ] occupationKet b.val) := by sorry
