-- Prove2me | Theorems.hex_82.hex_39.Thm_UnitaryProducts_scalarEntryMap_isHermitian
-- name    : UnitaryProducts.scalarEntryMap_isHermitian
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:10:38.183807+00:00
-- url     : https://prove2.me/theorems/8239f204-36ae-57fc-b0e8-17ed27bb24df
-- title:
--   Unitary Products: scalar Entry Map is Hermitian
-- statement:
--   For odd `f`, the entry map preserves Hermitian matrices (§3.1: "each $H^{(F)}(s)$ … is
--   Hermitian"); only oddness is used.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/TruncationLevels.lean#L35-L41
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/TruncationLevels.lean#L35-L41

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_e0.hex_75.Def_UnitaryProducts_Approximation_TruncationLevels
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open Set Finset Matrix

theorem UnitaryProducts.scalarEntryMap_isHermitian (f : ℝ → ℝ) (hodd : ∀ x, f (-x) = -f x)
    {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    (scalarEntryMap f A).IsHermitian := by sorry
