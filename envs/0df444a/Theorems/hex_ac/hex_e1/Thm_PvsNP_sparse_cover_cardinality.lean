-- Prove2me | Theorems.hex_ac.hex_e1.Thm_PvsNP_sparse_cover_cardinality
-- name    : PvsNP.sparse_cover_cardinality
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T19:27:34.547895+00:00
-- url     : https://prove2.me/theorems/ace16a9f-f7bc-4a76-99f4-d5d0e4c3a382
-- title:
--   Sparse-word covers with injective coordinate projections
-- statement:
--   Let finite families of Boolean words cover every word of weight exactly t on a given ground set. Suppose each family admits a coordinate projection to at most C coordinates that is injective on that family. The binomial number of weight-t words is at most the number of families times the sum of binomial coefficients from index zero through t on C coordinates.
-- source:
--   Information-set counting for affine covers of the exact degree-restricted minimum circuit size predicate.

import Mathlib

theorem PvsNP.sparse_cover_cardinality {I Part : Type*} [DecidableEq I]
    (ground : Finset I) (pieces : Finset Part) (words : Part → Finset (Finset I))
    (coordinates : Part → Finset I) (t capacity : ℕ)
    (covers : ∀ w ∈ ground.powersetCard t, ∃ part ∈ pieces, w ∈ words part)
    (bounded : ∀ part ∈ pieces, (coordinates part).card ≤ capacity)
    (injective : ∀ part ∈ pieces,
      Set.InjOn (fun w : Finset I => w ∩ coordinates part) (words part : Set (Finset I))) :
    ground.card.choose t ≤ pieces.card * (∑ k ∈ Finset.range (t + 1), capacity.choose k) := by sorry
