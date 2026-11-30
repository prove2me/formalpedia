-- Prove2me | Theorems.hex_9d.hex_5d.Thm_RamanujanNested_deficit_growth
-- name    : RamanujanNested.deficit_growth
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T07:54:25.669314+00:00
-- url     : https://prove2.me/theorems/9d5d2e4f-fee9-54f6-87dd-49da233177fe
-- title:
--   Ramanujan Nested: deficit growth
-- statement:
--   **The key global growth bound.** No case distinction and no arbitrary
--   cutoff are needed: the argument uses only the trivial ceiling `δ(N) ≤ N-1`,
--   valid everywhere. `δ(N+1)-δ(N) = δ(N)·(N+1-δ(N))/(N-1) ≥ δ(N)·2/(N-1)` (since
--   `N+1-δ(N) ≥ 2` follows directly from the ceiling), giving the stated
--   multiplicative bound.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/HerschfeldClosure.lean#L146-L153
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/HerschfeldClosure.lean#L146-L153

module
public import Definitions.hex_63.hex_99.Def_RamanujanNested_UnboundedChain
public import Mathlib
public import Definitions.hex_38.hex_00.Def_RamanujanNested_HerschfeldClosure
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Filter Topology

theorem RamanujanNested.deficit_growth {N : ℝ} (hN : 2 ≤ N) :
    deficit N * (N + 1) / (N - 1) ≤ deficit (N + 1) := by sorry
