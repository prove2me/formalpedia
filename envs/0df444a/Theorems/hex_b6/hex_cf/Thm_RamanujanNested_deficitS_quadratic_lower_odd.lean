-- Prove2me | Theorems.hex_b6.hex_cf.Thm_RamanujanNested_deficitS_quadratic_lower_odd
-- name    : RamanujanNested.deficitS_quadratic_lower_odd
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T06:57:27.748659+00:00
-- url     : https://prove2.me/theorems/b6cf2900-11c2-52fd-8e4c-f4a62084ddfc
-- title:
--   Ramanujan Nested: deficit S quadratic lower odd
-- statement:
--   **Quadratic-in-`j` lower bound on the deficit, odd `n`** — same shape as
--   `deficitS_quadratic_lower`, carrying the accumulated shrink-factor product
--   `∏ i < j, shrinkFactor n (N₀+i)` alongside the quadratic ratio.
--
--   Source: https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L841-L862
-- source:
--   https://github.com/Flaman55/RamanujanNestedRadicals/blob/2b932baf2e72426583ef47a1bb23b4458879e959/RamanujanNested/IdentityChainNthRoot.lean#L841-L862

module
public import Mathlib
public import Definitions.hex_91.hex_80.Def_RamanujanNested_IdentityChainNthRoot
set_option autoImplicit true
@[expose] public section
open RamanujanNested
open Finset
open Filter Topology

theorem RamanujanNested.deficitS_quadratic_lower_odd {n : ℕ} (hn : 2 ≤ n) (hodd : Odd n) {N₀ : ℝ}
    (hN₀ : 2 ≤ N₀) :
    ∀ j : ℕ, deficitS n N₀ * ((N₀ + (j : ℝ)) * (N₀ + (j : ℝ) - 1)) / (N₀ * (N₀ - 1)) *
        (∏ i ∈ range j, shrinkFactor n (N₀ + (i : ℝ))) ≤ deficitS n (N₀ + (j : ℝ)) := by sorry
