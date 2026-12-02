-- Prove2me | Theorems.hex_5d.hex_33.Thm_UnitaryProducts_Prose_truncation_changed_count_le
-- name    : UnitaryProducts.Prose.truncation_changed_count_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T22:40:59.059171+00:00
-- url     : https://prove2.me/theorems/5d3384f1-1822-591d-b2b0-6665e037f3fc
-- title:
--   Prose: truncation changed count le
-- statement:
--   Following Example 3.2: a row has no more changed entries than nonzero entries.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L102-L108
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L102-L108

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

theorem UnitaryProducts.Prose.truncation_changed_count_le (k : ℕ) (A : 𝕄) (i : Fin d) :
    (Finset.univ.filter fun j ↦ truncHerm k A i j ≠ A i j).card ≤
      (Finset.univ.filter fun j ↦ A i j ≠ 0).card := by sorry
