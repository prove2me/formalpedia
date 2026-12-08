-- Prove2me | Theorems.hex_b1.hex_13.Thm_Prove2MeFerroniHigashitaniInteriorEhrhart_dimension_170
-- name    : Prove2MeFerroniHigashitaniInteriorEhrhart.dimension_170
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:37:50.348309+00:00
-- url     : https://prove2.me/theorems/b1132664-cce2-518a-8edc-e70cd97047ea
-- title:
--   A literal 170-dimensional IDP lattice polytope counterexample
-- statement:
--   There is a full-dimensional lattice polytope with the integer decomposition property in dimension 170 such that the square of the interior count at dilation two is strictly smaller than the product of the counts at dilations one and three. [Original source](https://arxiv.org/html/2307.10852v4#S5.SS2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/ferroni-higashitani-early-interior-ehrhart/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/ferroni-higashitani-early-interior-ehrhart/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/ferroni-higashitani-early-interior-ehrhart/FORMALIZATION.md)
-- source:
--   Ferroni and Higashitani, Question 5.12(a), or 5.11(a) in arXiv v3, https://arxiv.org/html/2307.10852v4#S5.SS2

import Definitions.hex_23.hex_e3.Def_Prove2MeFerroniHigashitaniInteriorEhrhart

open Prove2MeFerroniHigashitaniInteriorEhrhart

open scoped BigOperators

theorem Prove2MeFerroniHigashitaniInteriorEhrhart.dimension_170 :
    ∃ V : Finset (Fin 170 → ℤ),
      (interior (polytope V)).Nonempty ∧ IDP (polytope V) ∧
      (interiorCount (polytope V) 2)^2 <
        interiorCount (polytope V) 1 * interiorCount (polytope V) 3 := by sorry
