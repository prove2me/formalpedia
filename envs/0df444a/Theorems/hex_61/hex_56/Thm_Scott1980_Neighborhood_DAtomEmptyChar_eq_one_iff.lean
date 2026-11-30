-- Prove2me | Theorems.hex_61.hex_56.Thm_Scott1980_Neighborhood_DAtomEmptyChar_eq_one_iff
-- name    : Scott1980.Neighborhood.DAtomEmptyChar_eq_one_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:13:23.237466+00:00
-- url     : https://prove2.me/theorems/615683a7-2034-5020-bd13-b51e011faa67
-- title:
--   Neighborhood: DAtom Empty Char eq one iff
-- statement:
--   The Neighborhood construction uses the DAtom Empty Char eq one iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L316-L336
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/DAtomDecidable.lean#L316-L336

import Definitions.hex_9f.hex_6d.Def_Scott1980_Neighborhood_Theorem88a
import Definitions.hex_49.hex_e4.Def_Scott1980_Neighborhood_Definition71
import Definitions.hex_da.hex_40.Def_Scott1980_Neighborhood_DAtomDecidable
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
variable (cons : ℕ → ℕ)
variable (incl : ℕ → ℕ)

theorem Scott1980.Neighborhood.DAtomEmptyChar_eq_one_iff
    (hcons : ∀ n m, cons (Nat.pair n m) = 1 ↔ ∃ k, P.X k ⊆ P.X n ∩ P.X m)
    (hincl : ∀ n m, incl (Nat.pair n m) = 1 ↔ P.X n ⊆ P.X m) (posC negC : ℕ) :
    DAtomEmptyChar P cons incl posC negC = 1 ↔
      DAtom P (decodeList posC) (decodeList negC) = ∅ := by sorry
