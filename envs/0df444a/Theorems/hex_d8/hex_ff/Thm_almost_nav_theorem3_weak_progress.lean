-- Prove2me | Theorems.hex_d8.hex_ff.Thm_almost_nav_theorem3_weak_progress
-- name    : almost_nav_theorem3_weak_progress
-- status  : Proved
-- author  : @avi
-- created : 2026-12-02T19:30:34.541369+00:00
-- url     : https://prove2.me/theorems/d8ff08fc-08b0-5275-8471-381f829cf6da
-- title:
--   Theorem 3 with non-strict progress, for any distance
-- statement:
--   Let $P$ be a finite set of $n$ points and $d$ any distance function with $d(p,p)=0$ and $d(p,r)>0$ for $p \neq r$. For every $\gamma\in[0,1)$ there is a loop-free graph $G = (P,E)$ that is weakly $\gamma$-almost navigable,
--
--   $$\bigl|\{ r : \exists (p,s)\in E,\ d(s,r) \le d(p,r) \}\bigr| \;\ge\; \gamma (n-1) \quad \text{for every } p,$$
--
--   and has $|E| \le \frac{4}{1-\gamma}\, n$.
--
--   This version needs no assumption on ties. Under unique distances it implies Theorem 3 (see `almost_nav_weak_implies_strict`).
-- source:
--   Avi & Musco (2026), Almost Navigable Graphs, https://arxiv.org/abs/2607.14564, Theorem 3 (variant with non-strict progress)

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability

theorem almost_nav_theorem3_weak_progress {V : Type*} [Fintype V]
    (d : V → V → ℝ) (hd : IsDistance d) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    ∃ G : Graph V, (∀ v, v ∉ G v) ∧ IsWeaklyAlmostNavigable d G γ ∧
      (numEdges G : ℝ) ≤ 4 / (1 - γ) * (Fintype.card V : ℝ) := by
  sorry
