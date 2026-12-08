-- Prove2me | Theorems.hex_4c.hex_3c.Thm_Prove2MeCirculantPermanents_quadratically_many_values
-- name    : Prove2MeCirculantPermanents.quadratically_many_values
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T04:54:03.660734+00:00
-- url     : https://prove2.me/theorems/4c3cce2c-7130-5b5a-9f17-812ce4e9ea08
-- title:
--   Quadratic lower bound on distinct permanent values
-- statement:
--   There is a positive real c and a natural threshold P₀ such that for every prime p ≥ P₀, the number of distinct permanent values of binary circulants of order p is at least c p². [Original source](https://documents.uow.edu.au/~jennie/WEBPDF/071_1979.pdf) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/docs/nss/quadratic-refinement.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/docs/nemeth-seberry-shu-status-search.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/nemeth-seberry-shu/FORMALIZATION.md)
-- source:
--   Németh, Seberry and Shu (1979), p. 181, conjectured O(p) distinct permanent values at prime order, https://documents.uow.edu.au/~jennie/WEBPDF/071_1979.pdf

import Definitions.hex_e0.hex_51.Def_Prove2MeCirculantPermanents

open Prove2MeCirculantPermanents

open scoped BigOperators

theorem Prove2MeCirculantPermanents.quadratically_many_values  :
    ∃ (c : ℝ) (P₀ : ℕ), 0 < c ∧ ∀ p ≥ P₀, p.Prime →
      c * (p : ℝ)^2 ≤ (permanentValues p).card := by sorry
