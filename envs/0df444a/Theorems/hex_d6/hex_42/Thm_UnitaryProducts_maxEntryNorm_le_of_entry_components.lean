-- Prove2me | Theorems.hex_d6.hex_42.Thm_UnitaryProducts_maxEntryNorm_le_of_entry_components
-- name    : UnitaryProducts.maxEntryNorm_le_of_entry_components
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:16:23.55446+00:00
-- url     : https://prove2.me/theorems/d6429692-3d16-5547-9140-494aa7503a75
-- title:
--   Unitary Products: max Entry Norm le of entry components
-- statement:
--   Scalar component errors imply a maximum-entry error: if every entry has real and imaginary
--   parts of modulus at most $\delta$, then $\|A\|_{\max}\le\sqrt2\,\delta$ (proof of Example
--   3.2(ii)).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/MaxEntryError.lean#L50-L55
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/MaxEntryError.lean#L50-L55

module
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_4a.hex_84.Def_UnitaryProducts_Approximation_EntryError
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_51.hex_28.Def_UnitaryProducts_Approximation_MaxEntryError
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator Topology
open Complex Set WithLp
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.maxEntryNorm_le_of_entry_components {A : 𝕄} {δ : ℝ} (hδ : 0 ≤ δ)
    (he : ∀ i j, |(A i j).re| ≤ δ ∧ |(A i j).im| ≤ δ) :
    (maxEntryNorm A : ℝ) ≤ √2 * δ := by sorry
