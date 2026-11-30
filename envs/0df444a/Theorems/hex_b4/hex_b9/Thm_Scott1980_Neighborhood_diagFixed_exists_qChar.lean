-- Prove2me | Theorems.hex_b4.hex_b9.Thm_Scott1980_Neighborhood_diagFixed_exists_qChar
-- name    : Scott1980.Neighborhood.diagFixed_exists_qChar
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:32.679638+00:00
-- url     : https://prove2.me/theorems/b4b9f38d-3664-5b1a-9e65-00813a836841
-- title:
--   Neighborhood: diag Fixed exists q Char
-- statement:
--   **The decidable witness relation underlying `DiagFixed`'s r.e.-ness, extracted.** Unfolding
--   `REPred`'s own definition (`p n ↔ ∃ i, q ⟨i,n⟩` with `q` recursively decidable via a `{0,1}`-valued
--   primitive-recursive `qChar`) exposes `qChar` directly: `DiagFixed P a n ↔ ∃ i, qChar ⟨i,n⟩ = 1`.
--   This is the "genuinely decidable, no unbounded search" ingredient that Theorem 8.8(c) Parts 2–4 gate
--   their primitive-recursive fold on.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88h.lean#L85-L91
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88h.lean#L85-L91

import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
import Definitions.hex_47.hex_68.Def_Scott1980_Neighborhood_Definition72
import Definitions.hex_82.hex_45.Def_Scott1980_Neighborhood_Theorem88h
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}

theorem Scott1980.Neighborhood.diagFixed_exists_qChar {P : ComputablePresentation V} {a : ApproximableMap V V}
    (ha : IsComputableMap P P a) :
    ∃ qChar : ℕ → ℕ, Nat.Primrec qChar ∧
      ∀ n, DiagFixed P a n ↔ ∃ i, qChar (Nat.pair i n) = 1 := by sorry
