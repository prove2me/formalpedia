-- Prove2me | Theorems.hex_6e.hex_cd.Thm_Scott1980_Neighborhood_D_X_surj
-- name    : Scott1980.Neighborhood.D_X_surj
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:50.071475+00:00
-- url     : https://prove2.me/theorems/6ecdbd70-cdf2-541f-b071-593cc558ffb9
-- title:
--   Neighborhood: D X surj
-- statement:
--   **Theorem 8.8(c), Part 3 of 6, second half.** Every `fixedNbhd a`-neighbourhood `Y` is
--   `D_X qChar cons c` for some list-code `c`: `P.surj` finds `Y`'s raw `V`-index, which is `DiagFixed`
--   since `Y` is `a`-fixed, and `D_X_of_diagFixed` finishes it.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88j.lean#L100-L108
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88j.lean#L100-L108

import Definitions.hex_56.hex_14.Def_Scott1980_Neighborhood_Theorem88i
import Definitions.hex_e2.hex_71.Def_Scott1980_Neighborhood_Theorem88j
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α} (P : ComputablePresentation V)
  (qChar cons : ℕ → ℕ)
variable {P qChar cons}

theorem Scott1980.Neighborhood.D_X_surj {a : ApproximableMap V V}
    (hqChar : ∀ n, DiagFixed P a n ↔ ∃ i, qChar (Nat.pair i n) = 1)
    (hcons : ∀ n m, cons (Nat.pair n m) = 1 ↔ ∃ k, P.X k ⊆ P.X n ∩ P.X m)
    {Y : Set α} (hY : (fixedNbhd a).mem Y) : ∃ c, D_X P qChar cons c = Y := by sorry
