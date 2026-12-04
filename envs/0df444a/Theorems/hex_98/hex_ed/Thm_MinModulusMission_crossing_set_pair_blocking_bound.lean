-- Prove2me | Theorems.hex_98.hex_ed.Thm_MinModulusMission_crossing_set_pair_blocking_bound
-- name    : MinModulusMission.crossing_set_pair_blocking_bound
-- status  : Proved
-- author  : @jarfo
-- created : 2026-10-15T17:20:41.200958+00:00
-- url     : https://prove2.me/theorems/98edd5e2-4ced-48c6-a691-b35ac4bc2469
-- title:
--   Crossing set pairs block at most $384/397$ of the cube
-- statement:
--   Let $t\ge0$ and let $\mathcal F$ be a finite family of pairs $(P,N)$ of disjoint subsets of $\{0,\dots,t-1\}$ such that
--
--   * $P\neq\varnothing$ and $|N|\le|P|+1$ for every pair, i.e. the *excess* $e=|P|-|N|$ is at least $-1$;
--   * the pairs *cross by excess*: for distinct pairs $r\neq r'$ with $e_r\le e_{r'}$, the set $N_r\cap P_{r'}$ is nonempty.
--
--   Say that $(P,N)$ *blocks* a set $p\subseteq\{0,\dots,t-1\}$ when $P\subseteq p$ and $N\cap p=\varnothing$. Then at most a fraction $384/397$ of all $2^t$ subsets are blocked by some pair:
--
--   $$397\cdot\#\{p\subseteq\{0,\dots,t-1\}:\ \exists (P,N)\in\mathcal F,\ P\subseteq p,\ N\cap p=\varnothing\}\;\le\;384\cdot 2^t.$$
--
--   The crossing condition makes the blocked cylinders pairwise disjoint, so the statement says $\sum_{\mathcal F}2^{-|P|-|N|}\le 384/397$. The constant $1$ would be trivial; the content is a uniform constant below $1$. The extremal value is believed to be $7/8$, attained by $P_j=\{j\}$, $N_j=\{1,\dots,j-1\}$ for $j=1,2,3$ (CP-SAT optimum for small $t$). A computer-assisted proof exists: give each excess class $e$ the window $[g_{e-1},g_e]$ with $g_e=\tfrac12-u^2/(2e+4)$, $u$ uniform on $[0,\tfrac12]$, and i.i.d. uniform labels; the events "the gap $[\max_N U,\min_P U)$ meets the window of $e_r$" are disjoint, and ball arithmetic shows each has probability at least $\tfrac{397}{384}2^{-|P|-|N|}$. That proof is not formalized. This is the set-pair inequality (Lemma B) used for long doubling paths and cycles in the cube-boundary inequality.
-- source:
--   Lemma B, unpublished notes on escaping paths (statement and computer-assisted proof), 2026.

import Mathlib

namespace MinModulusMission

theorem crossing_set_pair_blocking_bound (t : ℕ)
    (F : Finset (Finset (Fin t) × Finset (Fin t)))
    (hF : ∀ r ∈ F, Disjoint r.1 r.2 ∧ r.1.Nonempty ∧ r.2.card ≤ r.1.card + 1)
    (hcross : ∀ r ∈ F, ∀ r' ∈ F, r ≠ r' →
      (r.1.card : ℤ) - r.2.card ≤ (r'.1.card : ℤ) - r'.2.card → (r.2 ∩ r'.1).Nonempty) :
    397 * ((Finset.univ : Finset (Finset (Fin t))).filter
      (fun p => ∃ r ∈ F, r.1 ⊆ p ∧ Disjoint r.2 p)).card ≤ 384 * 2 ^ t := by sorry

end MinModulusMission
