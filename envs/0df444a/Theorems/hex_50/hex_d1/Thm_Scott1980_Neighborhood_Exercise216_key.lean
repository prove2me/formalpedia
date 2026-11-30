-- Prove2me | Theorems.hex_50.hex_d1.Thm_Scott1980_Neighborhood_Exercise216_key
-- name    : Scott1980.Neighborhood.Exercise216.key
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:27:11.390651+00:00
-- url     : https://prove2.me/theorems/50d11089-2354-5f7e-94c6-4740c9ef4e86
-- title:
--   Exercise216: key
-- statement:
--   **The recursive core of uniqueness.** Any `g` satisfying the three equations agrees with
--   `parityMap` on every principal (finite) element `σ⊥`. Recursion peels *two* tokens at a time
--   (mirroring `scan`'s own recursion `scan(00τ)=scanτ`): `1τ` and `01τ` are pinned directly by
--   `hg.one`/`hg.zeroOne` for *any* tail (no recursion needed there); `00τ` reduces to `τ` by
--   `hg.zeroZero`, decreasing structurally. The base case `σ = []` and the leftover singleton
--   `σ = [false]` (an odd trailing zero, never reached by the two-at-a-time step) are the two places
--   genuine order theory enters: `⊥ ≤ 1⊥` and `⊥ ≤ 01⊥` force `g(⊥) ≤ true` and `g(⊥) ≤ false`, and
--   `⊥` is the *only* element below both (`eq_botElt_of_le`, `𝒯`'s flatness); the singleton then
--   follows by squeezing `g(0⊥)` between `⊥` and `g(00⊥) = g(⊥)` via monotonicity.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise216.lean#L122-L156
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise216.lean#L122-L156

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_bb.hex_2d.Def_Scott1980_Neighborhood_Example23
import Definitions.hex_02.hex_57.Def_Scott1980_Neighborhood_Exercise216
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise216
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Exercise216.key (g : ApproximableMap B Example23.T) (hg : SatisfiesParityEquations g) :
    ∀ σ : Str, g.toElementMap (sigmaElt σ B.bot) = Example23.valElt (Example23.scan σ)
  := by sorry
