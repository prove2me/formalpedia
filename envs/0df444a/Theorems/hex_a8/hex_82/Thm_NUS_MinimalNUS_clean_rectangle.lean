-- Prove2me | Theorems.hex_a8.hex_82.Thm_NUS_MinimalNUS_clean_rectangle
-- name    : NUS.MinimalNUS.clean_rectangle
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T00:26:29.366809+00:00
-- url     : https://prove2.me/theorems/a882322d-236a-457a-91b8-e90c2a11b906
-- title:
--   Minimal NUS: clean rectangle
-- statement:
--   **Lemma 2.1 (Clean rectangle).**  If `μ` maps the rectangle `X × Y` into itself,
--   then `p ≤ 2^(|X|+|Y|−2)`, i.e. `|X| + |Y| ≥ log₂ p + 2`.
--
--   Source: https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L597-L809
-- source:
--   https://github.com/xinjiegit/ben_27_formalization/blob/f70352964007662e97a810c880abbfea1e2ea262/NUSLean/CleanRectangle.lean#L597-L809

import Definitions.hex_2f.hex_c3.Def_NUSLean_CollisionLattice
import Mathlib.Analysis.InnerProductSpace.Orientation
import Definitions.hex_39.hex_42.Def_NUSLean_CleanRectangle
set_option autoImplicit false
open NUS
open Finset Matrix
open scoped RealInnerProductSpace
open NUS.MinimalNUS
variable {p n : ℕ}

theorem NUS.MinimalNUS.clean_rectangle [Fact p.Prime] (S : MinimalNUS p n) (P : S.Pairing)
    (X Y : Finset (Fin n)) (hX : X.Nonempty) (hY : Y.Nonempty) (hXY : Disjoint X Y)
    (hinv : ∀ t ∈ rectangle X Y, P.μ t ∈ rectangle X Y) :
    p ≤ 2 ^ (X.card + Y.card - 2) := by sorry
