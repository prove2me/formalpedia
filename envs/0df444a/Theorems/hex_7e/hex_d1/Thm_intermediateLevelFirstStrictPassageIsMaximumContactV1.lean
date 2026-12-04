-- Prove2me | Theorems.hex_7e.hex_d1.Thm_intermediateLevelFirstStrictPassageIsMaximumContactV1
-- name    : intermediateLevelFirstStrictPassageIsMaximumContactV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T21:30:52.851728+00:00
-- url     : https://prove2.me/theorems/7ed13910-bed0-57a6-8159-9428488c76a5
-- title:
--   A strict first passage at an intermediate level gives a genuine maximum contact
-- statement:
--   For a right-continuous locally bounded real path, choose a level strictly between the running maxima at two deterministic endpoints. The first strict passage of that level lies after the earlier endpoint and no later than the later endpoint. At it the path is at or above the chosen level and attains its own running maximum, even if it only equals that level at the first-passage time.
-- source:
--   Pathwise geometry supporting Kyprianou (2006), Chapter 7, Exercise 7.5

import Mathlib.Topology.Instances.NNReal.Lemmas
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
open Set Filter Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

theorem intermediateLevelFirstStrictPassageIsMaximumContactV1
    {Ω : Type} (X : NNReal → Ω → ℝ) (w : Ω)
    (hR : ∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t)
    (hB : ∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t))
    (a b : NNReal) (c : ℝ)
    (hac : runningMaximum X a w < c) (hcb : c < runningMaximum X b w) :
    let t := sInf {u : NNReal | c < X u w}
    a < t ∧ t ≤ b ∧ c ≤ X t w ∧ X t w = runningMaximum X t w := by
  sorry
