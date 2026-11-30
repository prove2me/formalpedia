-- Prove2me | Theorems.hex_79.hex_48.Thm_P2M_Scott1980_Neighborhood_Exercise714_repred__exists_primrec_enum_2cc8dcc3152e
-- name    : P2M_Scott1980_Neighborhood_Exercise714_repred__exists_primrec_enum_2cc8dcc3152e
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:07:25.734811+00:00
-- url     : https://prove2.me/theorems/7948bfd4-3786-4d08-9de0-8df5f5b14a3b
-- title:
--   P2 M Scott1980 Neighborhood Exercise714 repred  exists primrec enum 2cc8dcc3152e: P2 M Scott1980 Neighborhood Exercise714 repred  exists primrec enum 2cc8dcc3152e
-- statement:
--   **A non-empty recursively enumerable relation is enumerated by a pair of primitive recursive
--   functions** (Scott's `f = {(X_{s(i)}, Y_{r(i)}) ∣ i ∈ ℕ}`). Apply `repred_exists_primrec_range` to
--   the `Nat.pair`-coded relation and split the resulting range function into its two coordinates.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise714.lean#L119-L141
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise714.lean#L119-L141

import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_90.hex_63.Def_Scott1980_Neighborhood_Exercise714
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood Scott1980.Neighborhood.Exercise714
open NeighborhoodSystem Domain.Recursive Scott1980.Neighborhood

theorem P2M_Scott1980_Neighborhood_Exercise714_repred__exists_primrec_enum_2cc8dcc3152e {p : ℕ → ℕ → Prop} (hp : REPred₂ p) {a b : ℕ}
    (hab : p a b) :
    ∃ s r : ℕ → ℕ, Nat.Primrec s ∧ Nat.Primrec r ∧
      ∀ n m, p n m ↔ ∃ i, s i = n ∧ r i = m := by sorry

alias «Scott1980».«Neighborhood».«Exercise714».«repred₂_exists_primrec_enum» := P2M_Scott1980_Neighborhood_Exercise714_repred__exists_primrec_enum_2cc8dcc3152e
