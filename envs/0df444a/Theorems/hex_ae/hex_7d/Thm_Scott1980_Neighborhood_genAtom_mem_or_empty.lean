-- Prove2me | Theorems.hex_ae.hex_7d.Thm_Scott1980_Neighborhood_genAtom_mem_or_empty
-- name    : Scott1980.Neighborhood.genAtom_mem_or_empty
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T21:50:18.143373+00:00
-- url     : https://prove2.me/theorems/ae7d8108-653e-5b76-9409-d7006e19f7b8
-- title:
--   Neighborhood: gen Atom mem or empty
-- statement:
--   The Neighborhood construction uses the gen Atom mem or empty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L200-L221
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise812c.lean#L200-L221

import Definitions.hex_a1.hex_53.Def_Scott1980_Neighborhood_Exercise812
import Definitions.hex_ee.hex_91.Def_Scott1980_Neighborhood_IntervalPrimrec
import Definitions.hex_86.hex_a7.Def_Scott1980_Neighborhood_Theorem88
import Definitions.hex_30.hex_7a.Def_Scott1980_Neighborhood_Exercise812c
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem

theorem Scott1980.Neighborhood.genAtom_mem_or_empty {γ : Type*} {D : NeighborhoodSystem γ} (hpos : D.IsPositive)
    (hdiff : D.DiffClosed) {Z : ℕ → Set γ} (hZ : ∀ n, D.mem (Z n)) (δ : ℕ → Bool) :
    ∀ n, genAtom Z D.master δ n = ∅ ∨ D.mem (genAtom Z D.master δ n) := by sorry
