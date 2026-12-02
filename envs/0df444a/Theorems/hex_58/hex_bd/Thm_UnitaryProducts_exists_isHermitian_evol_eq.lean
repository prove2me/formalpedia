-- Prove2me | Theorems.hex_58.hex_bd.Thm_UnitaryProducts_exists_isHermitian_evol_eq
-- name    : UnitaryProducts.exists_isHermitian_evol_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:05:13.081012+00:00
-- url     : https://prove2.me/theorems/58bd55e3-c562-5b40-b0e4-538fb9d9ee3f
-- title:
--   Unitary Products: exists is Hermitian evol eq
-- statement:
--   **Existence of the Hermitian logarithm.**  A unitary whose spectrum lies in the closed arc of
--   half-width `r < π` about `e^{iα}` is `e^{-iA}` for a Hermitian `A` within `r` of `-α` (the
--   pointwise existence in Lemma A.2 (existence and uniqueness)).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L124-L160
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L124-L160

module
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
set_option autoImplicit true
@[expose] public section
public section
open UnitaryProducts
open scoped Matrix.Norms.L2Operator
open NormedSpace Complex Set Real UnitaryProducts.Corrector
attribute [local instance] matrixCStarAlgebra
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.exists_isHermitian_evol_eq {U : 𝕄} {α r : ℝ} (hr0 : 0 ≤ r) (hr : r < π)
    (hU : star U * U = 1)
    (hspec : ∀ z ∈ spectrum ℂ U, ∃ θ ∈ Icc (α - r) (α + r), z = Complex.exp ((θ : ℂ) * I)) :
    ∃ A : 𝕄, A.IsHermitian ∧ ‖A - ((-α : ℝ) : ℂ) • 1‖ ≤ r ∧ evol A 1 = U := by sorry
