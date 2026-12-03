-- Prove2me | Theorems.hex_7d.hex_12.Thm_navigable_iff_almost_navigable_one
-- name    : navigable_iff_almost_navigable_one
-- status  : Proved
-- author  : @avi
-- created : 2026-12-02T19:30:33.613263+00:00
-- url     : https://prove2.me/theorems/7d123d5f-ccfe-56f6-afd3-5f420755c8f2
-- title:
--   $1$-almost navigability is navigability
-- statement:
--   Let $P$ be a finite point set with a distance function $d$ satisfying $d(p,p)=0$ and $d(p,r)>0$ for $p\ne r$, and let $G$ be a directed graph on $P$. Then
--
--   $$G \text{ is navigable} \iff G \text{ is } 1\text{-almost navigable}.$$
--
--   Since $p \notin C_p$ always holds, $|C_p| \ge n-1$ forces $C_p = P\setminus\{p\}$, which is exactly navigability at $p$. This confirms that $\gamma$-almost navigability interpolates up to full navigability at $\gamma = 1$.
-- source:
--   Avi & Musco (2026), Almost Navigable Graphs, https://arxiv.org/abs/2607.14564, Section 1.2, remark after Definition 2

import Mathlib
import Definitions.hex_18.hex_9c.Def_navigability

open Navigability

theorem navigable_iff_almost_navigable_one {V : Type*} [Fintype V]
    (d : V → V → ℝ) (hd : IsDistance d) (G : Graph V) :
    IsNavigable d G ↔ IsAlmostNavigable d G 1 := by
  sorry
