-- Prove2me | Theorems.hex_a1.hex_0d.Thm_UnitaryProducts_maxRowSum_le_sparsity_mul
-- name    : UnitaryProducts.maxRowSum_le_sparsity_mul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:04:48.003464+00:00
-- url     : https://prove2.me/theorems/a10d1694-8ad0-5744-a04c-cbfce1bea923
-- title:
--   Unitary Products: max Row Sum le sparsity mul
-- statement:
--   The largest absolute row sum of an $s$-sparse matrix with entries at most $c$ is at most
--   $sc$.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Sparse.lean#L118-L124
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/Sparse.lean#L118-L124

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

theorem UnitaryProducts.maxRowSum_le_sparsity_mul {A : 𝕄} {s : ℕ} {c : ℝ} (hc0 : 0 ≤ c)
    (hs : RowSparse s A) (hc : ∀ i j, ‖A i j‖ ≤ c) : (maxRowSum A : ℝ) ≤ s * c := by sorry
