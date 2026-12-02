-- Prove2me | Theorems.hex_79.hex_ec.Thm_UnitaryProducts_Prose_truncHerm_entry_zero
-- name    : UnitaryProducts.Prose.truncHerm_entry_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:54.98833+00:00
-- url     : https://prove2.me/theorems/79ec54b1-a506-514b-8c79-7bfe518000eb
-- title:
--   Prose: trunc Herm entry zero
-- statement:
--   Following Example 3.2: bit truncation preserves every zero matrix entry.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L95-L99
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L95-L99

module
public import Definitions.hex_a7.hex_60.Def_UnitaryProducts_Paper_OneVariable
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_77.hex_5e.Def_UnitaryProducts_Prose_FineSteps
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Topology ENNReal
open Set MeasureTheory Filter
open UnitaryProducts UnitaryProducts.Prose
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Prose.truncHerm_entry_zero (k : ℕ) (A : 𝕄) (i j : Fin d) (hz : A i j = 0) :
    truncHerm k A i j = 0 := by sorry
