-- Prove2me | Theorems.hex_49.hex_f8.Thm_CVQKD_Discrete_aliceTuple_coherent
-- name    : CVQKD.Discrete.aliceTuple_coherent
-- status  : Proved
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:38:04.132605+00:00
-- url     : https://prove2.me/theorems/49f8143f-8423-5083-a6e2-042d7600993c
-- title:
--   alice Tuple coherent (Discrete.Recovery.RecordKets)
-- statement:
--   In the `CVQKD.Discrete.Recovery.RecordKets` component of *Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6*, this theorem (`CVQKD.Discrete.aliceTuple_coherent`) establishes the formalized property **alice Tuple coherent** within the formalized continuous-variable quantum key distribution infrastructure framework.
--
--   Module context: Literal product kets on the full AB occupation indices. Bob's recorded coordinate y represents the coherent ket with amplitude conjugate(y).
--
--   It serves as a verified dependency in the end-to-end proof of `CVQKD.Discrete.Tests.radial_covariance_security` and `CVQKD.Discrete.Tests.refined_security` (topological level 1, importing 8 definition bundles and 1 child platform theorem).
--
--   **Formalization Note:** Formalized verbatim as `CVQKD.Discrete.aliceTuple_coherent` from `aleverrier/dm-cvqkd` at commit `e5494b5467b6fa07980dbcdc03ee4e838f9ba84f` (signature: `theorem CVQKD.Discrete.aliceTuple_coherent (x : Outcome n) : aliceTuple n (tupleCoherent (WithLp.ofLp x)) = opticalCoherent x`). Research proposed and directed by Anthony Leverrier; proof developed and formalized in Lean 4 by OpenAI's AI assistant; migrated to Prove2.me (including pure-Mathlib replacement of internal Physlib/QuantumInfo proof helpers) and verified by Antigravity.
-- source:
--   Anthony Leverrier, "Finite-key security of discrete-modulation CVQKD", Lean 4 release aleverrier/dm-cvqkd@e5494b5467b6; https://github.com/aleverrier/dm-cvqkd/blob/e5494b5467b6fa07980dbcdc03ee4e838f9ba84f/formal/CVQKD/Discrete/Recovery/RecordKets.lean#L19-L29

import Definitions.hex_50.hex_b2.Def_CVQKD_Components_FiniteCopyBobNormalization
import Definitions.hex_23.hex_58.Def_CVQKD_Components_FiniteCopyCoordinates
import Definitions.hex_df.hex_d7.Def_CVQKD_Components_OneCopyConditional
import Definitions.hex_6c.hex_34.Def_CVQKD_Discrete_Recovery_RecordKets
import Definitions.hex_80.hex_71.Def_CVQKD_Discrete_Recovery_TensorScore
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_2c.hex_84.Def_CVQKD_Heterodyne_Coherent
import Definitions.hex_1e.hex_54.Def_CVQKD_VirtualSymmetry_Geometry

noncomputable section
/-! Literal product kets on the full AB occupation indices. Bob's recorded
coordinate y represents the coherent ket with amplitude conjugate(y). -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace ENNReal Classical
open MeasureTheory CVQKD.Components CVQKD.Heterodyne CVQKD.Fock CVQKD.Purification CVQKD.VirtualSymmetry CVQKD.Invariant ContinuousLinearMap
open CVQKD
open CVQKD.Discrete
variable {n m : ℕ}

theorem CVQKD.Discrete.aliceTuple_coherent (x : Outcome n) :
    aliceTuple n (tupleCoherent (WithLp.ofLp x)) = opticalCoherent x := by sorry
