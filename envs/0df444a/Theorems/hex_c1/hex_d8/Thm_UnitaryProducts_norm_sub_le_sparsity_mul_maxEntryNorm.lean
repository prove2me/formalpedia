-- Prove2me | Theorems.hex_c1.hex_d8.Thm_UnitaryProducts_norm_sub_le_sparsity_mul_maxEntryNorm
-- name    : UnitaryProducts.norm_sub_le_sparsity_mul_maxEntryNorm
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:16:14.939696+00:00
-- url     : https://prove2.me/theorems/c1d8ca72-ae9a-5300-8587-0042338e80a1
-- title:
--   Unitary Products: norm sub le sparsity mul max Entry Norm
-- statement:
--   Zero preservation gives the support needed for the maximum-entry estimate:
--   $\|A-B\|\le s\|A-B\|_{\max}$ when $A$ is $s$-sparse and $B$ keeps its zero entries zero (§3.1,
--   $E=H(t)-H^{(F)}(t)$).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/MaxEntryError.lean#L41-L45
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Approximation/MaxEntryError.lean#L41-L45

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

theorem UnitaryProducts.norm_sub_le_sparsity_mul_maxEntryNorm {A B : 𝕄} {s : ℕ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hs : RowSparse s A)
    (hz : ∀ i j, A i j = 0 → B i j = 0) :
    ‖A - B‖ ≤ s * (maxEntryNorm (A - B) : ℝ) := by sorry
