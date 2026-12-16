-- Prove2me | Theorems.hex_92.hex_76.Thm_KissingNumber_CycleFibers_long_cycle_marks_41
-- name    : KissingNumber.CycleFibers.long_cycle_marks_41
-- status  : Proved
-- author  : @studer
-- created : 2026-12-16T19:49:59.422494+00:00
-- url     : https://prove2.me/theorems/9276c2a4-902a-5bda-b9ed-6bf646474e07
-- title:
--   Long odd cycles and fiber multiplicities in 41-vertex graphs of independence number at most 20
-- statement:
--   Let $G$ be a simple graph on 41 vertices with independence number at most 20. Let a shortest odd closed walk have length $g=2r+1\ge23$. There is a graph homomorphism onto the cyclic graph of order $g$ that sends the successive vertices of the walk to their own indices. Writing $n_i$ for its fiber sizes, there are periodic nonnegative integers $d_i$ with
--   $$n_i=1+d_i+d_{i+1},\qquad \sum_{i=0}^{g-1}d_i=20-r.$$
--   The complement of the fibers at offsets $1,3,\ldots,2r-1$ from $i$ has size $21+d_i$. In particular, at lengths 35, 33 and 31 there are respectively three, four and five marks counted with multiplicity.
-- source:
--   Graph reduction for the dimension-five kissing number mission, https://prove2.me/theorems/d0c2e77c-119b-44ea-8bc9-e0d35d82b7a1. The theorem concerns the long odd girth case of the negative graph.

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem KissingNumber.CycleFibers.long_cycle_marks_41 {W : Type} [Fintype W] {H : SimpleGraph W}
    (card : Fintype.card W = 41)
    (alpha : ∀ s : Finset W, (∀ x ∈ s, ∀ y ∈ s, ¬ H.Adj x y) → s.card ≤ 20)
    {x : W} (p : H.Walk x x) (r : ℕ) (hr : 11 ≤ r) (len : p.length = 2*r+1)
    (girth : ∀ y : W, ∀ q : H.Walk y y, q.length % 2 = 1 → p.length ≤ q.length) :
    ∃ (F : W → Fin (2*r+1)) (d : ℕ → ℕ),
      (∀ i : Fin (2*r+1), F (p.getVert i.val) = i) ∧
      (∀ y z, H.Adj y z → 
        ((↑(2*r+1 : ℕ) : ℤ) ∣ ((F y).val : ℤ) - (F z).val - (1 : ℤ) ∨
         (↑(2*r+1 : ℕ) : ℤ) ∣ ((F y).val : ℤ) - (F z).val + (1 : ℤ))) ∧
      (∀ i : ℕ, ((Finset.univ.filter fun v => (F v).val = i % (2*r+1)).card : ℤ) = 1 + (d i : ℤ) + d (i+1)) ∧
      (∀ i : ℕ, 41 - (∑ j ∈ Finset.range r, ((Finset.univ.filter fun v => (F v).val = (i+1+2*j) % (2*r+1)).card : ℤ)) = 21 + (d i : ℤ)) ∧
      (∀ i : ℕ, d (i+(2*r+1)) = d i) ∧
      (∑ i ∈ Finset.range (2*r+1), d i) + r = 20 := by sorry
