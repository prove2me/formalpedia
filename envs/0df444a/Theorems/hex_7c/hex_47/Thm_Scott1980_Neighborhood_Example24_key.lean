-- Prove2me | Theorems.hex_7c.hex_47.Thm_Scott1980_Neighborhood_Example24_key
-- name    : Scott1980.Neighborhood.Example24.key
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T07:22:58.521135+00:00
-- url     : https://prove2.me/theorems/7c472606-89fe-56dd-99c8-0f06fae9d7ca
-- title:
--   Example24: key
-- statement:
--   **The recursive core of uniqueness.** Any `g` satisfying the four equations agrees with
--   `runMap` on every principal (finite) element `σ⊥`. The recursion peels *one* token at a time,
--   matching `out`'s own case split: a leading `0` recurses via `hg.zero` (`Basic decreasing case`);
--   inside a run of `1`'s, a further `1` recurses via `hg.oneOne` (peeling to `1τ`, still one token
--   shorter); a `1` followed by `0` is pinned *directly* by `hg.oneZero` for any tail (no recursion);
--   the lone token `1` (nothing more) is pinned directly by `hg.one`; and the base case `σ = []` is
--   the one place order theory enters: `⊥ ≤ 1⊥` forces `g(⊥) ≤ g(1⊥) = ⊥` by monotonicity, and `⊥` is
--   already the least element, so `g(⊥) = ⊥`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L270-L290
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Example24.lean#L270-L290

import Definitions.hex_10.hex_e1.Def_Scott1980_Neighborhood_Approximable
import Definitions.hex_cb.hex_90.Def_Scott1980_Neighborhood_ExampleB
import Definitions.hex_4a.hex_1c.Def_Scott1980_Neighborhood_Example24
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Example24
open Scott1980.Neighborhood NeighborhoodSystem ExampleB

theorem Scott1980.Neighborhood.Example24.key (g : ApproximableMap B B) (hg : SatisfiesRunEquations g) :
    ∀ σ : Str, g.toElementMap (sigmaElt σ B.bot) = sigmaElt (out σ) B.bot
  := by sorry
