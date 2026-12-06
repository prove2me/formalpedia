-- Prove2me | Theorems.hex_7b.hex_45.Thm_PvsNP_selected_relations_follow_paired_local_predecessors
-- name    : PvsNP.selected_relations_follow_paired_local_predecessors
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T19:18:46.389131+00:00
-- url     : https://prove2.me/theorems/7b45d47b-83e9-5ede-a308-a7557823b6fd
-- title:
--   Relations can be certified on selected pairs of evolving cells
-- statement:
--   For two local evolutions, select some pairs of cells at each time. A relation holds on every selected pair if it holds on the selected initial pairs, the paired predecessors of each selected pair are also selected, and the local transition transfers the relation from matching predecessor slots to the output pair.
-- source:
--   Relational induction for selected dependencies of deterministic local evolutions.

import Mathlib

theorem PvsNP.selected_relations_follow_paired_local_predecessors {Left Right Symbol Slot : Type}
    (parentsLeft : ℕ → Left → Slot → Left)
    (parentsRight : ℕ → Right → Slot → Right)
    (ruleLeft : ℕ → Left → (Slot → Symbol) → Symbol)
    (ruleRight : ℕ → Right → (Slot → Symbol) → Symbol)
    (u : ℕ → Left → Symbol) (v : ℕ → Right → Symbol)
    (uStep : ∀ t a, u (t + 1) a = ruleLeft t a (fun k => u t (parentsLeft t a k)))
    (vStep : ∀ t b, v (t + 1) b = ruleRight t b (fun k => v t (parentsRight t b k)))
    (selected : ℕ → Left → Right → Prop) (relation : ℕ → Symbol → Symbol → Prop)
    (base : ∀ a b, selected 0 a b → relation 0 (u 0 a) (v 0 b))
    (parents : ∀ t a b, selected (t + 1) a b →
      ∀ k, selected t (parentsLeft t a k) (parentsRight t b k))
    (transfer : ∀ t a b, selected (t + 1) a b →
      ∀ x y : Slot → Symbol, (∀ k, relation t (x k) (y k)) →
        relation (t + 1) (ruleLeft t a x) (ruleRight t b y)) :
    ∀ t a b, selected t a b → relation t (u t a) (v t b) := by sorry
