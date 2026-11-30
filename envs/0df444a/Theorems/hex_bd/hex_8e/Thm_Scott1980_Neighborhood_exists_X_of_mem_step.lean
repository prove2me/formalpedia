-- Prove2me | Theorems.hex_bd.hex_8e.Thm_Scott1980_Neighborhood_exists_X_of_mem_step
-- name    : Scott1980.Neighborhood.exists_X_of_mem_step
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T22:58:30.355253+00:00
-- url     : https://prove2.me/theorems/bd8e339a-973e-50cb-8b2b-12dbb7d59d0e
-- title:
--   Neighborhood: exists X of mem step
-- statement:
--   **Exercise 8.27(b)(3)(b), single-pair case — the genuine mathematical content.** Given
--   `f := piDApply d (toApproxMap x)` relates `Y₀` to `Z₀`, produce `X` (a single `step`) with
--   `x.mem X`, `X ⊆ step Y₀ Z₀`, `(piD d).rel X X`.
--
--   The compactness-descent argument, in outline (`t := subU(↑Y₀)`):
--   1. Formula (ii) for the finitary projection `piDType d t` (at `t`'s own image of `x`) gives `W ⊆ Z₀`
--      with `piDType d t` self-relating `W`.
--   2. Both `(toApproxMap x).rel _ W`'s witness and `(piDType d t).rel W W` are pushed down, via
--      `t = ⨆ scPrincipal` and directed-sup compactness, to *some* self-consistent approximants
--      `i₀, i₁ ∈ scFamily t`.
--   3. A common refinement `k` (directedness of `scFamily t`) makes *both* facts hold simultaneously at
--      `T := k.1`: `(toApproxMap x).rel T W` (monotonicity) and `(piDType d (scPrincipal k)).rel W W`
--      (monotonicity of `piDType d`, since bigger domain element ⟹ bigger map).
--   4. `scPrincipal k` is *exactly* `subU`-fixed (self-consistency), so `piDType d (scPrincipal k))` is
--      *exactly* the type-projection `X`'s own self-test uses at `T` — no mismatch.
--
--   Source: https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L703-L764
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Exercise827.lean#L703-L764

import Definitions.hex_d4.hex_22.Def_Scott1980_Neighborhood_Exercise826
import Definitions.hex_fb.hex_5c.Def_Scott1980_Neighborhood_Exercise821
import Definitions.hex_42.hex_84.Def_Scott1980_Neighborhood_Exercise827
set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap

theorem Scott1980.Neighborhood.exists_X_of_mem_step (d : ApproximableMap U U) (x : (funSpace U U).Element)
    {Y₀ Z₀ : Set ℚ} (hmem : piDApply d (toApproxMap x) ∈ step Y₀ Z₀) :
    ∃ X, x.mem X ∧ X ⊆ (step Y₀ Z₀ : Set (ApproximableMap U U)) ∧ (piD d).rel X X := by sorry
