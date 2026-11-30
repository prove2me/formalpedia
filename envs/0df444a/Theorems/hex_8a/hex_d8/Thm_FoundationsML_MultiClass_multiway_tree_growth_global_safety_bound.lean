-- Prove2me | Theorems.hex_8a.hex_d8.Thm_FoundationsML_MultiClass_multiway_tree_growth_global_safety_bound
-- name    : FoundationsML.MultiClass.multiway_tree_growth_global_safety_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:48:36.442021+00:00
-- url     : https://prove2.me/theorems/8ad84914-d5bd-536f-82cf-3ee767bf6348
-- title:
--   Multi-way branching: leaves stay below $e(k-1)w_m/(k-1)$ after an acceptable $k$-way expansion (Mansour–McAllester, Lemma 5.4)
-- statement:
--   This is the quantitative core of Lemma 5.4 (global safety) in Mansour and McAllester, *Boosting with Multi-Way Branching in Decision Trees* (NIPS 1999).
--
--   Fix $\gamma\in(0,1)$ and let
--   $$
--   e(n)=\prod_{i=1}^{n-1}\Bigl(1-\frac{\gamma}{i}\Bigr).
--   $$
--   In the multi-branch tree-growth procedure with target size $s>0$, a $k$-way branch with $k\ge3$ is **acceptable** for the current tree $T'$ only if
--   $$
--   |T'|<\frac{e(k)\,s\,\gamma}{2k}.
--   $$
--
--   Consider an internal node $m$ with $k\ge3$ children, expanded when the tree was $T'$, with $n'=|T'|>0$. Its weight $w_m$ is at least the average weight $I_0/n'$, where $I_0=I(T')$. The remainder of the run is described by index values $I_0,I_1,\dots,I_J$ with $I_J\ge0$. Among its steps there is a set $B$ of at least $s/2$ binary expansions, each expanding a node of weight $u_j$ at least $w_\ell\ge0$, and
--   $$
--   I_{j+1}\le I_j-\gamma u_j\ (j\in B),\qquad I_{j+1}\le I_j\ (j\notin B).
--   $$
--
--   **Lemma.** Under these conditions,
--   $$
--   w_\ell\le\frac{e(k)\,w_m}{k}\qquad\text{and}\qquad w_\ell\le\frac{e(k-1)\,w_m}{k-1}.
--   $$
--
--   Applied with $w_\ell$ the largest leaf weight in the final tree, this is the global-safety condition $\max_\ell e(v_\ell)w_\ell/v_\ell\le\min_m e(v_m-1)w_m/(v_m-1)$ of the VW-tree that $T$ induces. Through Lemma 5.2 it gives the main theorem $I(T)\le e(|T|)\le|T|^{-\gamma}$ for $\gamma$-boosting runs of the multi-branch procedure.
--
--   **Formalization Note** The tree is abstracted to the sequence of index values after the expansion of $m$ and the set $B$ of binary steps.
-- source:
--   Mansour and McAllester, Boosting with Multi-Way Branching in Decision Trees, NIPS 12 (1999), pp. 300-306, https://proceedings.nips.cc/paper_files/paper/1999/file/e1696007be4eefb81b1a1d39ce48681b-Paper.pdf, Section 4 (acceptability condition, p. 304) and Section 5, proof of Lemma 5.4, pp. 305-306

import Mathlib

namespace FoundationsML.MultiClass

open Finset in
theorem multiway_tree_growth_global_safety_bound (γ : ℝ) (hγ0 : 0 < γ) (hγ1 : γ < 1) (s : ℝ) (hs : 0 < s) (k : ℕ) (hk : 3 ≤ k)
    -- the index along the remainder of the run, after the expansion of `m`
    (J : ℕ) (I u : ℕ → ℝ) (B : Finset ℕ) (hB : B ⊆ range J)
    (hBcard : s / 2 ≤ (B.card : ℝ)) (wl : ℝ) (hwl0 : 0 ≤ wl) (hu : ∀ j ∈ B, wl ≤ u j)
    (hdec : ∀ j < J, I (j + 1) ≤ I j - (if j ∈ B then γ * u j else 0)) (hIJ : 0 ≤ I J)
    -- the tree `T'` at the time `m` was expanded
    (n' : ℝ) (hn' : 0 < n') (wm : ℝ) (hwm : I 0 / n' ≤ wm) :
    let e : ℕ → ℝ := fun n => ∏ i ∈ range (n - 1), (1 - γ / (i + 1))
    -- acceptability of the `k`-way branch chosen at `m`
    n' < e k * s * γ / (2 * k) →
    wl ≤ e k * wm / k ∧ wl ≤ e (k - 1) * wm / (k - 1) := by sorry

end FoundationsML.MultiClass
