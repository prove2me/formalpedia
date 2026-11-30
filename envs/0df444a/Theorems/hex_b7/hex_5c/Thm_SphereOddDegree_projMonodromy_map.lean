-- Prove2me | Theorems.hex_b7.hex_5c.Thm_SphereOddDegree_projMonodromy_map
-- name    : SphereOddDegree.projMonodromy_map
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:54:19.20913+00:00
-- url     : https://prove2.me/theorems/b75cc3db-8839-537b-acd3-0bb5f05ca811
-- title:
--   Sphere Odd Degree: proj Monodromy map
-- statement:
--   The monodromy of the `proj n`-image of an upstairs path from `a` to `b`
--   sends `a` (as the canonical element of the fibre over `proj n a`) to `b`. This
--   is the compatibility of monodromy with lifts, specialised to `proj n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L105-L107
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L105-L107

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
import Theorems.hex_77.hex_d2.Thm_SphereOddDegree_proj_isCoveringMap

set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.projMonodromy_map (n : ℕ) {a b : Sphere n} (γ : Path.Homotopic.Quotient a b) :
    projMonodromy n (γ.map ⟨proj n, (proj_isCoveringMap n).continuous⟩) ⟨a, rfl⟩ = ⟨b, rfl⟩ := by sorry
