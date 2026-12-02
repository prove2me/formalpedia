-- Prove2me | Theorems.hex_cd.hex_b1.Thm_UnitaryProducts_exists_switchTime_of_finset
-- name    : UnitaryProducts.exists_switchTime_of_finset
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:19:07.541476+00:00
-- url     : https://prove2.me/theorems/cdb12b54-352c-5c15-ab70-f6c61df0f238
-- title:
--   Unitary Products: exists switch Time of finset
-- statement:
--   **Cutting `[0, T]` at finitely many points.**  A finite set `S` of points at most `T`,
--   containing `0` and `T`, cuts `[0, T]` into `n` consecutive pieces of positive length, with
--   `n + 1 ≤ #S`, whose open interiors contain no point of `S`.  Remove `T`, cut `[0, T']` at the
--   next largest point `T'`, and append the piece `(T', T)`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Pieces.lean#L30-L69
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/Pieces.lean#L30-L69

module
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open Set Finset Matrix
open scoped Matrix.Norms.L2Operator
variable {d : ℕ}

theorem UnitaryProducts.exists_switchTime_of_finset {S : Finset ℝ} {T : ℝ} (hT : 0 ≤ T) (h0 : 0 ∈ S)
    (hTS : T ∈ S) (hS : ∀ x ∈ S, x ≤ T) :
    ∃ (n : ℕ) (τ : ℕ → ℝ), (∀ j, 0 < τ j) ∧ switchTime τ n = T ∧
      (∀ j < n, ∀ x ∈ S, x ∉ Ioo (switchTime τ j) (switchTime τ (j + 1))) ∧ n + 1 ≤ #S := by sorry
