-- Prove2me | Theorems.hex_a6.hex_97.Thm_Prove2MeBrownMol_inner_disk_counterfamily
-- name    : Prove2MeBrownMol.inner_disk_counterfamily
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:46:10.772167+00:00
-- url     : https://prove2.me/theorems/a697c837-1b10-5375-b3ba-eeafe3125df6
-- title:
--   Nonzero inner-disk roots at every sufficiently large order 5r+1
-- statement:
--   For every sufficiently large natural r there exists a tree on 5r+1 vertices of diameter four whose subtree polynomial has a nonzero complex root at distance less than one half from −1/2. [Original source](https://arxiv.org/pdf/1810.08655#page=14) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/brown-mol/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/brown-mol/ROOT_REVIEW.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/lean/Conjectures/BrownMolInfiniteFamily.lean)
-- source:
--   Brown and Mol, On the roots of the subtree polynomial, Conjecture 4.2, https://arxiv.org/pdf/1810.08655#page=14

import Definitions.hex_1d.hex_fb.Def_Prove2MeBrownMol

open Prove2MeBrownMol

open scoped BigOperators

theorem Prove2MeBrownMol.inner_disk_counterfamily  :
    ∃ N : ℕ, ∀ r ≥ N, ∃ G : SimpleGraph (Fin (5*r+1)),
      G.IsTree ∧ G.diam = 4 ∧
      ∃ z : ℂ, z ≠ 0 ∧ (subtreePolynomial G).IsRoot z ∧ ‖z+(1/2 : ℂ)‖ < 1/2 := by sorry
