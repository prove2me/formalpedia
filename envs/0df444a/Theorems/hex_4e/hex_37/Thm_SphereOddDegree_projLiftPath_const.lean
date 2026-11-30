-- Prove2me | Theorems.hex_4e.hex_37.Thm_SphereOddDegree_projLiftPath_const
-- name    : SphereOddDegree.projLiftPath_const
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:58:43.643544+00:00
-- url     : https://prove2.me/theorems/4e377b78-5644-464c-8866-7011a902be26
-- title:
--   Sphere Odd Degree: proj Lift Path const
-- statement:
--   The lift of a `const` path is the `const` path: lifting the trivial path at
--   `proj n e`, starting at `e`, yields the trivial path at `e`. Specialises
--   `IsCoveringMap.liftPath_const` to `proj n`.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L195-L198
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/OddSphereDegree/Monodromy.lean#L195-L198

import Definitions.hex_18.hex_a7.Def_NRR_OddSphereDegree_Covering
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_b9.hex_17.Def_NRR_OddSphereDegree_Monodromy
set_option autoImplicit true
noncomputable section
open SphereOddDegree
open CategoryTheory unitInterval

theorem SphereOddDegree.projLiftPath_const (n : ℕ) (e : Sphere n) (x : RP n) (hpe : x = proj n e) :
    projLiftPath n (.const _ x) e hpe = .const _ e := by sorry
