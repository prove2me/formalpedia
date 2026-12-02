-- Prove2me | Theorems.hex_4c.hex_54.Thm_UnitaryProducts_norm_entry_le_maxEntryNorm
-- name    : UnitaryProducts.norm_entry_le_maxEntryNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:04:52.003298+00:00
-- url     : https://prove2.me/theorems/4c545b73-8e5e-50ca-851a-01985b8a40ce
-- title:
--   Unitary Products: norm entry le max Entry Norm
-- statement:
--   Every entry is at most $\|A\|_{\max}$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Sparse.lean#L127-L130
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Sparse.lean#L127-L130

module
public import Definitions.hex_f0.hex_19.Def_UnitaryProducts_Approximation_Adiabatic
public import Definitions.hex_95.hex_c1.Def_UnitaryProducts_Evolution_Exponential
public import Definitions.hex_13.hex_5e.Def_UnitaryProducts_Approximation_Sparse
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator NNReal
open NormedSpace Set Finset Matrix
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.norm_entry_le_maxEntryNorm (A : 𝕄) (i j : Fin d) :
    ‖A i j‖ ≤ (maxEntryNorm A : ℝ) := by sorry
