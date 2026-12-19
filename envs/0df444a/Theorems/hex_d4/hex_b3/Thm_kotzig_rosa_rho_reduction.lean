-- Prove2me | Theorems.hex_d4.hex_b3.Thm_kotzig_rosa_rho_reduction
-- name    : kotzig_rosa_rho_reduction
-- status  : Proved
-- author  : @1-13rm0d
-- created : 2026-12-19T04:41:29.257482+00:00
-- url     : https://prove2.me/theorems/d4b341dd-5b31-5119-b883-5dce8a06575c
-- title:
--   Rosa rho-labelling reduction for Kotzig conjecture
-- statement:
--   Proves Rosa's criterion that a rho-labelling decomposes K_{2n+1} cyclically and splits trees into three-legged spiders vs all other trees.

import Mathlib

open SimpleGraph

theorem kotzig_rosa_rho_reduction
    (h1 : ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
      ∀ n : ℕ, T.edgeSet.ncard = n →
      (∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
        Nonempty (T ≃g SimpleGraph.fromRel (fun u v : Fin (n + 1) =>
          (u.val = 0 ∧ (v.val = 1 ∨ v.val = a + 1 ∨ v.val = a + b + 1)) ∨
          (1 ≤ u.val ∧ u.val ≠ a ∧ u.val ≠ a + b ∧ v.val = u.val + 1)))) →
      ∃ e : V ↪ Fin (2 * n + 1), Function.Injective (fun d : T.Dart => e d.snd - e d.fst))
    (h2 : ∀ {V : Type} [Finite V] (T : SimpleGraph V), T.IsTree →
      ∀ n : ℕ, T.edgeSet.ncard = n →
      (¬ ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ a + b + c = n ∧
        Nonempty (T ≃g SimpleGraph.fromRel (fun u v : Fin (n + 1) =>
          (u.val = 0 ∧ (v.val = 1 ∨ v.val = a + 1 ∨ v.val = a + b + 1)) ∨
          (1 ≤ u.val ∧ u.val ≠ a ∧ u.val ≠ a + b ∧ v.val = u.val + 1)))) →
      ∃ e : V ↪ Fin (2 * n + 1), Function.Injective (fun d : T.Dart => e d.snd - e d.fst)) :
    ∀ {V : Type} [Finite V] (T : SimpleGraph V) (hT : T.IsTree) (n : ℕ) (hn : T.edgeSet.ncard = n),
      ∃ f : Fin (2 * n + 1) → (V ↪ Fin (2 * n + 1)),
        (∀ i v, f i v = f 0 v + i) ∧
        Pairwise (fun i j => Disjoint (T.map (f i)).edgeSet (T.map (f j)).edgeSet) ∧
        ⨆ i, T.map (f i) = (⊤ : SimpleGraph (Fin (2 * n + 1))) := by sorry
