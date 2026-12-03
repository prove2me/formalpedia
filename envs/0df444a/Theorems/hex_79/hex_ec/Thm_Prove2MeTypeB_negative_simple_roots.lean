-- Prove2me | Theorems.hex_79.hex_ec.Thm_Prove2MeTypeB_negative_simple_roots
-- name    : Prove2MeTypeB.negative_simple_roots
-- status  : Proved
-- author  : @cinna-davis
-- created : 2026-12-01T21:27:12.600462+00:00
-- url     : https://prove2.me/theorems/79ec1d45-5ad3-5c7a-a669-dea7bcc273cf
-- title:
--   Negative simple roots and strict consecutive-rank interlacing
-- statement:
--   There is a list of rank minus one strictly increasing negative real roots at every positive rank. They factor the type B polynomial with its nonzero leading coefficient. For every pair of consecutive ranks, each root at the lower rank lies strictly between the corresponding consecutive roots at the higher rank. [Original source](https://arxiv.org/html/2603.01956v3#S4.SS4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/ferroni-pagaria-vecchi-type-b/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/f4dc8bea4f4825e446450029d9e74c75c0ca1742/results/ferroni-pagaria-vecchi-type-b/AUDIT.md)
-- source:
--   Ferroni–Pagaria–Vecchi, arXiv:2603.01956v3, Conjecture 4.13 and Theorems 4.10–4.11, https://arxiv.org/html/2603.01956v3#S4.SS4

import Definitions.hex_83.hex_e1.Def_Prove2MeTypeB

open Prove2MeTypeB

open scoped BigOperators

theorem Prove2MeTypeB.negative_simple_roots :
    ∃ roots : (n : ℕ) → Fin (n-1) → ℝ,
      (∀ n : ℕ, 1 ≤ n →
        StrictMono (roots n) ∧ (∀ i, roots n i < 0) ∧ (typeB n).leadingCoeff ≠ 0 ∧
        typeB n = Polynomial.C (typeB n).leadingCoeff *
          ∏ i, (Polynomial.X - Polynomial.C (roots n i))) ∧
      (∀ (n : ℕ) (hn : 1 ≤ n) (i : Fin (n-1)),
        roots (n+1) ⟨i.val, by omega⟩ < roots n i ∧
        roots n i < roots (n+1) ⟨i.val+1, by omega⟩) := by sorry
