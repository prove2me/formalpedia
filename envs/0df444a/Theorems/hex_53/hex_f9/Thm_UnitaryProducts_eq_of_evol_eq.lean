-- Prove2me | Theorems.hex_53.hex_f9.Thm_UnitaryProducts_eq_of_evol_eq
-- name    : UnitaryProducts.eq_of_evol_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:05:04.457421+00:00
-- url     : https://prove2.me/theorems/53f94c26-9653-597c-a187-a8090977197b
-- title:
--   Unitary Products: eq of evol eq
-- statement:
--   **Uniqueness of the Hermitian logarithm** in a window of width `< 2π` (Lemma A.2 (existence
--   and uniqueness): both
--   logarithms are `argBranch` of the same exponential, as $\theta \mapsto e^{-i\theta}$ is one-to-one
--   on the window).
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L224-L228
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Walks/LogarithmBranch.lean#L224-L228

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

theorem UnitaryProducts.eq_of_evol_eq [NeZero d] {A B : 𝕄} {α r : ℝ} (hr : r < π)
    (hA : A.IsHermitian) (hAn : ‖A - ((-α : ℝ) : ℂ) • 1‖ ≤ r)
    (hB : B.IsHermitian) (hBn : ‖B - ((-α : ℝ) : ℂ) • 1‖ ≤ r)
    (h : evol A 1 = evol B 1) : A = B := by sorry
