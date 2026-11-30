-- Prove2me | Theorems.hex_54.hex_45.Thm_PvsNP_PortWalkCatalog_card_small_reversible_walk_unions
-- name    : PvsNP.PortWalkCatalog.card_small_reversible_walk_unions
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T14:03:17.27289+00:00
-- url     : https://prove2.me/theorems/54456dd7-2ee0-4a89-aa21-c733e5cb2c87
-- title:
--   Counting small unions of walks on reversible ports
-- statement:
--   Consider a finite vertex set V and finite port set A, where every edge selected by a port admits a reverse port. Any family of nonempty subsets, each of size at most ell and expressible as the union of the ranges of at most t finite walks, contains at most |V|^t (|A|+2)^(2 ell) distinct subsets. The walks may have arbitrary length and revisit vertices.
-- source:
--   A finite coding lemma for the expander-walk address schedule.

import Mathlib

theorem PvsNP.PortWalkCatalog.card_small_reversible_walk_unions {V Port : Type} [DecidableEq V] [Fintype V] [Fintype Port] [Nonempty V]
    (step : V → Port → V) (reversible : ∀ v p, ∃ q, step (step v p) q = v)
    (catalog : Finset (Finset V)) (t ell : ℕ)
    (witness : ∀ S ∈ catalog, S.Nonempty ∧ S.card ≤ ell ∧
      ∃ walks : List (V × List Port), walks.length ≤ t ∧
        (walks.flatMap (fun walk => walk.2.scanl step walk.1)).toFinset = S) :
    catalog.card ≤ Fintype.card V ^ t * (Fintype.card Port + 2) ^ (2 * ell) := by sorry
