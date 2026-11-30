-- Prove2me | Theorems.hex_4d.hex_b9.Thm_SphereOddDegree_inducedOnRPFiberMap_projMonodromyPerm
-- name    : SphereOddDegree.inducedOnRPFiberMap_projMonodromyPerm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:13:15.79981+00:00
-- url     : https://prove2.me/theorems/4db93e21-f58d-5508-b386-df3fee3b5d8d
-- title:
--   Sphere Odd Degree: induced On RPFiber Map proj Monodromy Perm
-- statement:
--   The descended-odd-map naturality, specialised to a loop and expressed as an
--   intertwining of the monodromy permutations. For a loop `γ` at `x`, the fibre map
--   of `f` conjugates the base-point permutation to the descended-loop permutation:
--   it sends `projMonodromyPerm n γ`-orbits to `projMonodromyPerm n (γ.map fbar)`-
--   orbits. This is the loop-level form of `inducedOnRPFiberMap_projMonodromy`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L386-L392
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L386-L392

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.inducedOnRPFiberMap_projMonodromyPerm (n : ℕ) (f : C(Sphere n, Sphere n))
    (hf : IsOddMap f) {x : RP n} (γ : Path.Homotopic.Quotient x x)
    (e : proj n ⁻¹' {x}) :
    inducedOnRPFiberMap n f hf (projMonodromyPerm n γ e)
      = projMonodromyPerm n (γ.map ⟨inducedOnRP f hf, (inducedOnRP f hf).continuous⟩)
          (inducedOnRPFiberMap n f hf e) := by sorry
