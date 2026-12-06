-- Prove2me | Theorems.hex_61.hex_c6.Thm_PvsNP_proper_scope_tests_cannot_distinguish_sum_fibers
-- name    : PvsNP.proper_scope_tests_cannot_distinguish_sum_fibers
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:18:55.156054+00:00
-- url     : https://prove2.me/theorems/61c6645b-b9b7-5321-a752-a43d5bf95d25
-- title:
--   A global sum constraint is invisible to all proper coordinate scopes
-- statement:
--   In a finite coordinate space over an additive commutative group, every word can be changed outside any proper coordinate scope to achieve any given total sum. Consequently every test of a proper scope that holds for all words of one given sum holds for all words.
-- source:
--   Single parity-check codes, generalized to additive commutative groups and arbitrary predicates on proper coordinate scopes.

import Mathlib

open scoped BigOperators

theorem PvsNP.proper_scope_tests_cannot_distinguish_sum_fibers {Index Symbol : Type} [Fintype Index] [DecidableEq Index] [AddCommGroup Symbol]
    (test : (scope : Finset Index) → (scope → Symbol) → Prop)
    (target : Symbol)
    (valid : ∀ word : Index → Symbol, (∑ i, word i) = target →
      ∀ scope, scope ≠ Finset.univ → test scope (fun i => word i.val)) :
    ∀ (word : Index → Symbol) scope, scope ≠ Finset.univ →
      test scope (fun i => word i.val) := by sorry
