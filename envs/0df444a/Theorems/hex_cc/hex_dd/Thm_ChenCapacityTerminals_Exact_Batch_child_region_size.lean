-- Prove2me | Theorems.hex_cc.hex_dd.Thm_ChenCapacityTerminals_Exact_Batch_child_region_size
-- name    : ChenCapacityTerminals.Exact.Batch.child_region_size
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T22:04:04.144184+00:00
-- url     : https://prove2.me/theorems/ccdd758f-2c9e-5b09-b78e-aeb00885a748
-- title:
--   Theorem 3.2: a child region with $j$ surviving labels has size $\le 1+(U/\eta)j$
-- statement:
--   This is the region-size bound in the proof of Theorem 3.2: "A current region with $j$ surviving labels has size at most $1+(U/\eta)j$ by the third part of Lemma 3.1 in its parent."
--
--   Let $D$ have nonnegative capacities, nonroot set $N$ (with $q\notin N$), and integer masses $b(v)\ge1+\deg^-(v)$ on $N$. Suppose $D$ is conditioned at rate $\eta>0$:
--   $$\eta\,b(X)\le f_D(X)\qquad\text{for all }X\subseteq N .$$
--   Let $U>0$, and let $B\subseteq N$ minimize $f_D(X)-U|J\cap X|$ over $X\subseteq N$ (Lemma 3.1). Then the child network $D|B$ satisfies
--   $$|B|+1+\#\{\text{arcs with heads in }B\}\ \le\ 1+\frac U\eta\,|J\cap B| .$$
--   Here $1+|B|$ counts the vertices of $D|B$ including the contracted root $q$. So a region with $j=|J\cap B|$ surviving labels has size at most $1+(U/\eta)j$.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 3, proof of Theorem 3.2: 'A current region with j surviving labels has size at most 1 + (U/η)j by the third part of Lemma 3.1 in its parent.'

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace ChenCapacityTerminals.Exact.Batch

open Finset in
theorem child_region_size {V E : Type} [DecidableEq V] (arcs : Finset E) (tl hd : E → V) (c : E → ℝ)
    (hc : ∀ e ∈ arcs, 0 ≤ c e) (N : Finset V) (q : V) (hqN : q ∉ N) (U η : ℝ) (hU : 0 < U)
    (hη : 0 < η) (b : V → ℕ) (hb : ∀ v ∈ N, 1 + (arcs.filter fun e => hd e = v).card ≤ b v)
    -- D is conditioned at rate η for the mass b
    (hcond : ∀ X ⊆ N, η * (X.sum fun v => (b v : ℝ)) ≤
      arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0)
    -- B is the Lemma 3.1 minimizer for the group J
    (J B : Finset V) (hBN : B ⊆ N)
    (hB : ∀ X : Finset V, X ⊆ N →
      (arcs.sum fun e => if tl e ∉ B ∧ hd e ∈ B then c e else 0) - U * (J ∩ B).card ≤
      (arcs.sum fun e => if tl e ∉ X ∧ hd e ∈ X then c e else 0) - U * (J ∩ X).card) :
    -- the child region D|B has size (vertices incl. q, plus arcs) at most 1 + (U/η) |J ∩ B|
    ((B.card + 1 + (arcs.filter fun e => hd e ∈ B).card : ℕ) : ℝ) ≤
      1 + U / η * (J ∩ B).card := by sorry

end ChenCapacityTerminals.Exact.Batch
