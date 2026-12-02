-- Prove2me | Theorems.hex_7a.hex_a7.Thm_UnitaryProducts_Prose_truncation_error_sparsity_le_dim
-- name    : UnitaryProducts.Prose.truncation_error_sparsity_le_dim
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:04:02.930947+00:00
-- url     : https://prove2.me/theorems/7aa734d8-dbc4-5994-bce7-3fd942a7e60d
-- title:
--   Prose: truncation error sparsity le dim
-- statement:
--   Section 3: the largest changed-entry count along the path is at most `d`.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L66-L71
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Prose/FineSteps.lean#L66-L71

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

theorem UnitaryProducts.Prose.truncation_error_sparsity_le_dim (H : ℝ → 𝕄) (k : ℕ) :
    (⨆ s : Icc (0 : ℝ) 1, ⨆ i : Fin d,
      (Finset.univ.filter fun j ↦ truncHerm k (H s) i j ≠ H s i j).card) ≤ d := by sorry
