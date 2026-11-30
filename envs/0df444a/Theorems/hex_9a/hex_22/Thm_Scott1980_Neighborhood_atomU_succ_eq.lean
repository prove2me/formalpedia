-- Prove2me | Theorems.hex_9a.hex_22.Thm_Scott1980_Neighborhood_atomU_succ_eq
-- name    : Scott1980.Neighborhood.atomU_succ_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:35:59.35801+00:00
-- url     : https://prove2.me/theorems/9a229012-b8e4-5051-a632-4871d045c107
-- title:
--   Neighborhood: atom U succ eq
-- statement:
--   **Closed form for `atomU`**: with `Yseq` in hand, `atomU` satisfies exactly the same
--   recursive description as `genAtom Yseq U.master` — the choices made by `split` are, after
--   the fact, forced (`split_fst_eq_inter_Yseq` handles the `true` branch; the `false` branch
--   follows algebraically from `I ∪ J = B`, `I ∩ J = ∅`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L449-L480
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88.lean#L449-L480

import Definitions.hex_41.hex_25.Def_Scott1980_Neighborhood_Definition87
import Mathlib.Data.Fintype.Pi
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem
variable {α : Type*}
variable (split : Set α → Set ℚ → Set α → Set ℚ × Set ℚ)
variable (X : ℕ → Set α) (Δ : Set α)
variable (hΔ : Δ.Nonempty) (hsplit : SplitSpec split)
include hΔ hsplit

theorem Scott1980.Neighborhood.atomU_succ_eq (δ : ℕ → Bool) (n : ℕ) :
    atomU split X Δ δ (n + 1) =
      atomU split X Δ δ n ∩ (if δ n then Yseq split X Δ n else U.master \ Yseq split X Δ n) := by sorry
