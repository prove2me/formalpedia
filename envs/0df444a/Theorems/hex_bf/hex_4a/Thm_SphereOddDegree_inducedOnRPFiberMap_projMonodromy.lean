-- Prove2me | Theorems.hex_bf.hex_4a.Thm_SphereOddDegree_inducedOnRPFiberMap_projMonodromy
-- name    : SphereOddDegree.inducedOnRPFiberMap_projMonodromy
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:13:05.612051+00:00
-- url     : https://prove2.me/theorems/bf4aabf1-dc71-525b-a64c-b1b2cbe2b0af
-- title:
--   Sphere Odd Degree: induced On RPFiber Map proj Monodromy
-- statement:
--   The Sphere Odd Degree construction uses the induced On RPFiber Map proj Monodromy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L353-L379
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L353-L379

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.inducedOnRPFiberMap_projMonodromy (n : ℕ) (f : C(Sphere n, Sphere n))
    (hf : IsOddMap f) {x y : RP n} (γ : Path.Homotopic.Quotient x y)
    (e : proj n ⁻¹' {x}) :
    inducedOnRPFiberMap n f hf (projMonodromy n γ e)
      = projMonodromy n (γ.map ⟨inducedOnRP f hf, (inducedOnRP f hf).continuous⟩)
          (inducedOnRPFiberMap n f hf e) := by sorry
