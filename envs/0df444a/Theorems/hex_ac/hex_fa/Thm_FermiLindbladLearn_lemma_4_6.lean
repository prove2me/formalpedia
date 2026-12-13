-- Prove2me | Theorems.hex_ac.hex_fa.Thm_FermiLindbladLearn_lemma_4_6
-- name    : FermiLindbladLearn.lemma_4_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:36:32.126707+00:00
-- url     : https://prove2.me/theorems/acfa49c3-4d20-5f43-8da7-d4b10910bf07
-- title:
--   Lemma 4.6 — triangular error propagation $e_v\le\sum_u p(v,u)a_u\le(\sum_{j\le L}d^j)a$
-- statement:
--   Let $\mathcal V$ be a finite directed graph whose edges strictly increase an integer rank (hence without directed cycles), and let $e_v,a_v\ge0$ satisfy $e_v\le a_v+\sum_{v\to w}e_w$ for every $v$. If $p(v,u)$ is the number of directed paths from $v$ to $u$, including the trivial path, then $e_v\le\sum_u p(v,u)a_u$. In particular, if the graph has depth at most $L$, out-degree at most $d$ and $a_v\le a$, then $e_v\le(\sum_{j=0}^Ld^j)a$.
--
--   Differences from the source:
--   - encoding: $p(v,u)$, the number of directed paths from $v$ to $u$ including the trivial path → $\sum_{n<|\mathcal V|}(\mathrm{Adj}^n)_{v,u}$; reason: $(\mathrm{Adj}^n)_{v,u}$ counts paths with $n$ edges, and ranks strictly increase along a path, so no path has $|\mathcal V|$ or more edges; same number
--   - encoding: depth at most $L$ → $\mathrm{Adj}^n=0$ for every $n>L$; reason: no path has more than $L$ edges; same condition
-- source:
--   Möbus, Stilck França, Rouzé, Learning Local Fermionic Lindbladians under Parity Superselection, arXiv:2610.00448v1, Lemma 4.6, p. 12

import Mathlib

set_option autoImplicit false
open scoped BigOperators Matrix

namespace FermiLindbladLearn

/-- Lemma 4.6 (Triangular error propagation), arXiv:2610.00448v1, p. 12. Let `V` be a finite
directed graph (edge relation `adj`) whose edges strictly increase an integer rank `ρ` (so it has
no directed cycles), and let `e, a ≥ 0` satisfy `e_v ≤ a_v + Σ_{v→w} e_w` for every `v`. With
`p(v,u) = Σ_{n} (Adj^n)_{v,u}` the number of directed paths from `v` to `u` including the trivial
path (paths have fewer than `|V|` edges), (i) `e_v ≤ Σ_u p(v,u) a_u`; (ii) if the graph has depth
at most `L` (no path with more than `L` edges), out-degree at most `d` and `a_v ≤ a`, then
`e_v ≤ (Σ_{j=0}^{L} d^j) a`. -/
theorem lemma_4_6 {V : Type} [Fintype V] [DecidableEq V] (adj : V → V → Prop) [DecidableRel adj]
    (rank : V → ℤ) (hrank : ∀ v w, adj v w → rank v < rank w) (e a : V → ℝ)
    (he : ∀ v, 0 ≤ e v) (ha : ∀ v, 0 ≤ a v)
    (hrec : ∀ v, e v ≤ a v + ∑ w ∈ Finset.univ.filter (fun w => adj v w), e w) :
    let Adj : Matrix V V ℕ := fun v w => if adj v w then 1 else 0
    let paths : V → V → ℕ := fun v u => ∑ n ∈ Finset.range (Fintype.card V), (Adj ^ n) v u
    (∀ v, e v ≤ ∑ u, (paths v u : ℝ) * a u) ∧
    ∀ (L d : ℕ) (abd : ℝ), (∀ n, L < n → Adj ^ n = 0) →
      (∀ v, (Finset.univ.filter (fun w => adj v w)).card ≤ d) → (∀ v, a v ≤ abd) →
      ∀ v, e v ≤ (∑ j ∈ Finset.range (L + 1), (d : ℝ) ^ j) * abd := by sorry

end FermiLindbladLearn
