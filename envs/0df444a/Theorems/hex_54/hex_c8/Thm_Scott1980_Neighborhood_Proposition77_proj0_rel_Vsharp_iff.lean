-- Prove2me | Theorems.hex_54.hex_c8.Thm_Scott1980_Neighborhood_Proposition77_proj0_rel_Vsharp_iff
-- name    : Scott1980.Neighborhood.Proposition77.proj0_rel_Vsharp_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:19:53.729239+00:00
-- url     : https://prove2.me/theorems/54c8cbca-90ee-5d6e-bfc0-4d0cfdb0e9b0
-- title:
--   Proposition77: proj0 rel Vsharp iff
-- statement:
--   The index characterization of `proj0Map` against the `Vsharp` enumeration. `V_m proj₀ V_k` iff
--   `k = 0` (`V_k = Γ`) or `m` is an even node index `2a+2` with `V_{p a} ⊆ V_k` (the left child).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Combinators77.lean#L179-L199
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Combinators77.lean#L179-L199

import Definitions.hex_6d.hex_ed.Def_Scott1980_Neighborhood_Proposition77
import Definitions.hex_16.hex_f5.Def_Scott1980_Neighborhood_Combinators77
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive Example61
variable {α : Type*}
open Scott1980.Neighborhood.Proposition77
variable {D : NeighborhoodSystem α} (hD : ∀ X, D.mem X → X.Nonempty)

theorem Scott1980.Neighborhood.Proposition77.proj0_rel_Vsharp_iff (P : ComputablePresentation D) (m k : ℕ) :
    (proj0Map hD).rel (Vsharp D P m) (Vsharp D P k) ↔
      k = 0 ∨ (m % 2 = 0 ∧ m ≠ 0 ∧ Vsharp D P (m / 2 - 1).unpair.1 ⊆ Vsharp D P k) := by sorry
