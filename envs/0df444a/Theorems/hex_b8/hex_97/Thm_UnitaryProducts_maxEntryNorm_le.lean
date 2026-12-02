-- Prove2me | Theorems.hex_b8.hex_97.Thm_UnitaryProducts_maxEntryNorm_le
-- name    : UnitaryProducts.maxEntryNorm_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:04:47.811938+00:00
-- url     : https://prove2.me/theorems/b897cb84-d954-5319-b2e3-3bd144bcce1f
-- title:
--   Unitary Products: max Entry Norm le
-- statement:
--   A uniform bound $c\ge0$ on the entries bounds $\|A\|_{\max}$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Sparse.lean#L133-L136
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Sparse.lean#L133-L136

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

theorem UnitaryProducts.maxEntryNorm_le {A : 𝕄} {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ i j, ‖A i j‖ ≤ c) :
    (maxEntryNorm A : ℝ) ≤ c := by sorry
