-- Prove2me | Theorems.hex_8f.hex_1b.Thm_Prove2MeNovelliThibonMonomialProduct_monomial_product
-- name    : Prove2MeNovelliThibonMonomialProduct.monomial_product
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T06:17:03.178392+00:00
-- url     : https://prove2.me/theorems/8f1bf335-8e60-520b-ac15-3789f0a008ea
-- title:
--   The q and t exponents of every signed monomial product
-- statement:
--   For every partition μ of n≥1, the finite-alphabet modified Macdonald family has Laurent Schur coordinates. For each Schur index λ, the signed q-exponent sum is the tableau count d_λ times the sum of binomial(μ_r,2). The signed t_j-exponent sum is d_λ times μ_(j+1) for every leg parameter j. [Original source](https://arxiv.org/html/2502.09072v2#S5.SS7) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/novelli-thibon/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/novelli-thibon/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/novelli-thibon/FORMALIZATION.md)
-- source:
--   Novelli and Thibon, Conjecture 5.7 and equation (88), with the index corrected by the source example, https://arxiv.org/html/2502.09072v2#S5.SS7

import Definitions.hex_45.hex_95.Def_Prove2MeNovelliThibonMonomialProduct

open Prove2MeNovelliThibonMonomialProduct

open scoped BigOperators

theorem Prove2MeNovelliThibonMonomialProduct.monomial_product (n : ℕ) (hn : 1 ≤ n) (μ : Shape n) (hμ : Partition μ) :
    ∃ c : Shape n → (Exponent n →₀ ℤ), IsSchurExpansion μ c ∧
      ∀ shape : Shape n, Partition shape →
        (∑ e ∈ (c shape).support, c shape e*e.1)=(rowPairs μ : ℤ)*(verticalTableaux shape : ℤ) ∧
        ∀ j : Fin n, (∑ e ∈ (c shape).support, c shape e*e.2 j)=
          (rowSize μ (j.val+1) : ℤ)*(verticalTableaux shape : ℤ) := by sorry
