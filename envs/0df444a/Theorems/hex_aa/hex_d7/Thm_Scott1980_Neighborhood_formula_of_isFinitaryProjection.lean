-- Prove2me | Theorems.hex_aa.hex_d7.Thm_Scott1980_Neighborhood_formula_of_isFinitaryProjection
-- name    : Scott1980.Neighborhood.formula_of_isFinitaryProjection
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T10:24:09.06907+00:00
-- url     : https://prove2.me/theorems/aad789ca-fcf1-53cc-94bf-b14092f1cc20
-- title:
--   Neighborhood: formula of is Finitary Projection
-- statement:
--   **Theorem 8.5, `(i) ⟹ (ii)` (Scott 1981, PRG-19), assembled.** If `a` is a finitary projection,
--   it satisfies Scott's step-closure formula.
--
--   Given `Y ∈ a(x)`: since `a` is idempotent, `w := a(x)` is itself `a`-fixed, and `e ⟨w, _⟩ : F.Element`
--   decomposes (Exercise 2.9, via `sectionMap`'s `Claim′`) as a union of `sectionMap e`'s values on
--   `F`-principals `↑W` for `W ∈ e ⟨w, _⟩`; picking the `W` witnessing `Y`, compactness reflection turns
--   `(e.symm ↑W).1` into a genuine `E`-principal `↑X`. `X ⊆ Y` and `X a X` both come from `X`'s defining
--   equation `a(↑X) = ↑X` (inherited from `FixSet`); `x.mem X` comes from `↑X ≤ w = a(x) ≤ x` (the last
--   step using `a ≤ I_E`).
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L388-L426
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem85.lean#L388-L426

import Definitions.hex_3a.hex_02.Def_Scott1980_Neighborhood_Definition83
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_ab.hex_ed.Def_Scott1980_Neighborhood_Theorem85
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
universe u
variable {α : Type u} {E : NeighborhoodSystem α}
variable {a : ApproximableMap E E}
variable {β : Type u} {F : NeighborhoodSystem β} (e : FixSet a ≃o F.Element)

theorem Scott1980.Neighborhood.formula_of_isFinitaryProjection {a : ApproximableMap E E} (h : IsFinitaryProjection a) :
    ∀ (x : E.Element) {Y : Set α}, (a.toElementMap x).mem Y ↔
      E.mem Y ∧ ∃ X, x.mem X ∧ X ⊆ Y ∧ a.rel X X := by sorry
