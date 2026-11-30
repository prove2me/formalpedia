-- Prove2me | Theorems.hex_90.hex_09.Thm_Scott1980_Neighborhood_Subsystem_subsystem_iff_subset_of_common
-- name    : Scott1980.Neighborhood.Subsystem.subsystem_iff_subset_of_common
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T03:53:41.776893+00:00
-- url     : https://prove2.me/theorems/9009a68a-5637-5cf8-862c-40b8e16284ab
-- title:
--   Subsystem: subsystem iff subset of common
-- statement:
--   **Scott's remark (the prose after Definition 6.10).** Once `D₀` and `D₁` both sit inside a
--   common system `E` as subdomains, the subdomain relation between them is just inclusion of
--   neighbourhood families: `D₀ ◁ D₁ ↔ D₀ ⊆ D₁`.
--
--   * `→` is the `sub` clause of `D₀ ◁ D₁`.
--   * `←` builds `D₀ ◁ D₁` from `D₀ ⊆ D₁`: the masters agree because both equal `E`'s master, and
--     the `inter_closed` clause routes through `E` — an intersection `X ∩ Y` of `D₀`-neighbourhoods
--     lying in `D₁` lies in `E` (since `D₁ ⊆ E`), and `D₀ ◁ E` then returns it to `D₀`.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition610.lean#L101-L109
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Definition610.lean#L101-L109

import Definitions.hex_55.hex_74.Def_Scott1980_Neighborhood_Basic
import Definitions.hex_7b.hex_48.Def_Scott1980_Neighborhood_Definition610
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
variable {α : Type*}
open Scott1980.Neighborhood.Subsystem

theorem Scott1980.Neighborhood.Subsystem.subsystem_iff_subset_of_common {D₀ D₁ E : NeighborhoodSystem α}
    (h₀ : D₀ ◁ E) (h₁ : D₁ ◁ E) :
    D₀ ◁ D₁ ↔ ∀ {X : Set α}, D₀.mem X → D₁.mem X := by sorry
