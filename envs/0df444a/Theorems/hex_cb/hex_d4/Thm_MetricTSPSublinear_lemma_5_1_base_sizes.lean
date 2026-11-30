-- Prove2me | Theorems.hex_cb.hex_d4.Thm_MetricTSPSublinear_lemma_5_1_base_sizes
-- name    : MetricTSPSublinear.lemma_5_1_base_sizes
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T12:53:03.487054+00:00
-- url     : https://prove2.me/theorems/cbd422a1-db0c-56bf-a597-ef7bd6282e80
-- title:
--   Lemma 5.1(1): candidate edges and $\mathbb E|H_1|\le 2nk_1/k_0$
-- statement:
--   **Lemma 5.1(1)** of Azarmehr–Behnezhad (fragment decomposition, size of the base terminals), in expectation.
--
--   **Sampling.** Let $d$ be a metric on $n$ points. Samples are tuples of $k$ uniformly random codes in $\{0,\dots,2^m-1\}$ with $2^m\ge n$; the sampled set is the set of codes that are points. Let $S_0$ come from $k_0\ge1$ codes and $S_1$ from $k_1$ codes. Edges are ordered by weight, ties broken by a fixed edge order (the Kruskal key).
--
--   1. *Candidate edges:* $(s,u)$ is a candidate edge if $s\neq u$ and it is no heavier than the lightest edge from $s$ to $S_0$, or no heavier than the lightest edge from $u$ to $S_0$. Equivalently, $d(s,u)\le d(s,S_0)$ or $d(s,u)\le d(u,S_0)$, up to ties.
--   2. *High-degree filter:* $H_1$ is the set of other endpoints of candidate edges at the vertices of $S_1$, and $S_{\mathrm{root}}=S_0\cup H_1$.
--
--   **Claim.** For every metric $d$:
--
--   1. the expected number of (ordered) candidate edges is at most $2n\cdot2^m/k_0$:
--   $$\mathbb E_{S_0}\Big[\sum_s\#\{u:\ (s,u)\text{ candidate}\}\Big]\le\frac{2n\,2^m}{k_0};$$
--   2. the expected size of $H_1$ is at most $2nk_1/k_0$:
--   $$\mathbb E_{S_0,S_1}\big[|H_1|\big]\le\frac{2nk_1}{k_0}.$$
--
--   With $2^m=\Theta(n)$, $k_0=n^{1-a_0}$ and $k_1=\tilde O(n^{1-2a_0})$, these give the paper's bounds: $|Q_0|=\tilde O(n^{1+a_0})$, and $|H_1|=\tilde O(n^{1-a_0})$ and hence $|S_{\mathrm{root}}|=\tilde O(n^{1-a_0})$ (Lemma 5.1(1)).
--
--   **Formalization Note** `MTSPS9.IsCand`, `MTSPS9.H1`, `MTSPS9.ptsOf` and `MTSPS9.Tup` are from the published definition module `MTSPR_IX1`. Expectations are written as sums over all sample tuples, the right-hand sides being multiplied by the number of tuples $(2^m)^{k}$.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.1, Lemma 5.1(1) and Constructing S_root (pp.34-35)

import Mathlib
import Definitions.hex_ed.hex_e4.Def_MTSPR_IX1

open scoped Classical

namespace MetricTSPSublinear

theorem lemma_5_1_base_sizes {n : ℕ} (d : Fin n → Fin n → ℝ) (hd : DoublingMST.IsMetric d)
    {m k0 k1 : ℕ} (hk0 : 0 < k0) (hnK : n ≤ 2 ^ m) :
    ∑ t : MTSPS9.Tup m k0, ∑ s : Fin n,
        ((Finset.univ.filter (fun u => MTSPS9.IsCand d (MTSPS9.ptsOf t) s u)).card : ℝ) ≤
      2 * n * ((2 : ℝ) ^ m / k0) * ((2 : ℝ) ^ m) ^ k0 ∧
    ∑ x : MTSPS9.Tup m k0 × MTSPS9.Tup m k1,
        ((MTSPS9.H1 d (MTSPS9.ptsOf x.1) (MTSPS9.ptsOf x.2)).card : ℝ) ≤
      2 * n * k1 / k0 * (((2 : ℝ) ^ m) ^ k0 * ((2 : ℝ) ^ m) ^ k1) := by sorry

end MetricTSPSublinear
