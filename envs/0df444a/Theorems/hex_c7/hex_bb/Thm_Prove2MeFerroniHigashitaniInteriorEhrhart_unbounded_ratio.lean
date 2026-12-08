-- Prove2me | Theorems.hex_c7.hex_bb.Thm_Prove2MeFerroniHigashitaniInteriorEhrhart_unbounded_ratio
-- name    : Prove2MeFerroniHigashitaniInteriorEhrhart.unbounded_ratio
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:38:16.16473+00:00
-- url     : https://prove2.me/theorems/c7bb72c3-c051-5816-9f14-f454225261d9
-- title:
--   The failure ratio is arbitrarily large
-- statement:
--   For every real R>0 there is a full-dimensional IDP lattice polytope with a positive middle count and ratio of first times third to middle squared strictly larger than R. [Original source](https://arxiv.org/html/2307.10852v4#S5.SS2) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/ferroni-higashitani-early-interior-ehrhart/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/ferroni-higashitani-early-interior-ehrhart/AUDIT.md) · [Existing Lean work](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/ferroni-higashitani-early-interior-ehrhart/FORMALIZATION.md)
-- source:
--   Ferroni and Higashitani, Question 5.12(a), or 5.11(a) in arXiv v3, https://arxiv.org/html/2307.10852v4#S5.SS2

import Definitions.hex_23.hex_e3.Def_Prove2MeFerroniHigashitaniInteriorEhrhart

open Prove2MeFerroniHigashitaniInteriorEhrhart

open scoped BigOperators

theorem Prove2MeFerroniHigashitaniInteriorEhrhart.unbounded_ratio (R : ℝ) (_hR : 0<R) :
    ∃ d : ℕ, ∃ V : Finset (Fin d → ℤ),
      (interior (polytope V)).Nonempty ∧ IDP (polytope V) ∧
      0 < interiorCount (polytope V) 2 ∧
      R < (interiorCount (polytope V) 1 : ℝ)*interiorCount (polytope V) 3 /
        ((interiorCount (polytope V) 2 : ℝ)^2) := by sorry
