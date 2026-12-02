-- Prove2me | Theorems.hex_73.hex_69.Thm_UnitaryProducts_Paper_unitary_product_evolution
-- name    : UnitaryProducts.Paper.unitary_product_evolution
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T20:30:03.572223+00:00
-- url     : https://prove2.me/theorems/7369504d-b1f7-50e5-b82b-8b4fa2079fca
-- title:
--   Paper: unitary product evolution
-- statement:
--   Supports "a finite product is the exact evolution of a piecewise-constant Hamiltonian" (§1,
--   first paragraph; the product is that of equation (2.4) (`eq:piecewise-product`)): unitaries $U_0,
--   \dots, U_{n-1}$ have
--   Hermitian generators $A_j$ with $e^{-iA_j} = U_j$, and the product (2.4) (`eq:piecewise-product`) of
--   the family equal to
--   $A_j$
--   on $(j,j+1)$ is $U_{n-1} \cdots U_0$.
--
--   Reading the statement against the paper:
--   * `evol (A j) 1` is $e^{-iA_j}$, `pieceProduct (fun _ ↦ 1) A n` is (2.4) (`eq:piecewise-product`)
--   with all durations $1$,
--     and `((List.range n).map U).reverse.prod` is $U_{n-1} \cdots U_0$, latest factor on the left.
--   * Unitarity of $U_j$ is `star (U j) * U j = 1`.
--   * Only `A j` with `j < n` is constrained; the proof pads with `A j = 0` beyond.
--   * That (2.4) (`eq:piecewise-product`) is the end value of the evolution of the piecewise-constant
--   family is the piecewise
--     clause of `regulated_evolution_rounded`.
--   * Stronger than the paper's setting: no $d \ge 1$.
--
--   The paper states this as a standard fact, without proof. The proof: (1) each $U_j$ has a Hermitian
--   logarithm (`exists_isHermitian_evol_eq_of_unitary`, by the continuous functional calculus with a
--   branch cut off the finite spectrum); (2) induction on $m \le n$ telescopes the product.
--
--   Source: https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L344-L367
-- source:
--   https://github.com/mjarret/products-of-unitaries-lean/blob/e466af3c130b08e9f6376fe0bc7f4d04f47ad0a6/UnitaryProducts/Evolution/RoundedClockEvolution.lean#L344-L367

module
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator
open Complex Set Real Filter MeasureTheory
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ

theorem UnitaryProducts.Paper.unitary_product_evolution :
    ∀ (n : ℕ) (U : ℕ → 𝕄), (∀ j < n, star (U j) * U j = 1) →
      ∃ A : ℕ → 𝕄, (∀ j, (A j).IsHermitian) ∧ (∀ j < n, UnitaryProducts.evol (A j) 1 = U j) ∧
        UnitaryProducts.pieceProduct (fun _ ↦ 1) A n = ((List.range n).map U).reverse.prod := by sorry
