-- Prove2me | Theorems.hex_98.hex_1b.Thm_GMCPBandit_Regret_shortlist_margin_majorant
-- name    : GMCPBandit.Regret.shortlist_margin_majorant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:18:15.618531+00:00
-- url     : https://prove2.me/theorems/981bddbf-03db-5b65-8129-8b50408c1add
-- title:
--   Per-round regret majorant (EC.41): regret $\le\sum_{i,j\in\mathcal K_o}\Delta_{ij}\mathbf 1\{0<\Delta_{ij}\le e_i+e_j\}$
-- statement:
--   Let $\mathcal K=\{1,\dots,K\}$ be partitioned as $\mathcal K_o\cup\mathcal K_s$ (every decision lies in at least one of the two sets). Let $m\in\mathbb R^{\mathcal K}$ be the true expected rewards at the current covariate, and let $h$ be a margin such that every $k\in\mathcal K_s$ is beaten by more than $h$: $m_k+h<m_j$ for some $j$. Let $r$ be first-level predictions with $|r_k-m_k|\le h/4$ for all $k$, and let $w$ be second-level predictions with $|w_k-m_k|\le e_k$ for $k\in\mathcal K_o$. The bi-level policy plays
--   $$\pi=\arg\max_{k\in\Pi}w_k,\qquad\Pi=\Big\{i:\ r_i\ge\max_jr_j-\frac h2\Big\},$$
--   for an arbitrary tie-breaking rule. Then
--   $$
--   \max_km_k-m_\pi\ \le\ \sum_{i\in\mathcal K_o}\sum_{j\in\mathcal K_o}(m_i-m_j)\,\mathbf 1\{0<m_i-m_j\le e_i+e_j\}.
--   $$
--
--   This is the per-round decomposition (EC.41) in the proof of Theorem 1, sharpened. Accurate first-level predictions keep an optimal decision in the shortlist and remove every decision of $\mathcal K_s$. Hence a regret occurs only between two decisions of $\mathcal K_o$, and only when their reward gap is smaller than the sum of the second-level errors. Taking expectations over the covariate, the margin condition A.2 bounds each term by $C R_{\max}(e_i+e_j)^2$. With whole-sample errors $e_k=O(t^{-1/2})$ this gives a per-round regret of $O(1/t)$, which sums to the $\log T$ regret of Theorem 1.
-- source:
--   Wang, Wei and Yao, Online Learning and Decision-Making under Generalized Linear Model with High-Dimensional Data, arXiv:1812.02962v1, pp. ec6–ec7, proof of Theorem 1, Regret in part 3, (EC.41)–(EC.43); p. 14, bi-level structure of the G-MCP-Bandit (shortlist with h/2); p. 8, A.3 (margin h for K_s)

import Mathlib
import Definitions.hex_51.hex_81.Def_GMCPBandit_Regret_Model
import Definitions.hex_91.hex_76.Def_GMCPBandit_Regret_Algorithm

open MeasureTheory ProbabilityTheory

namespace GMCPBandit.Regret

/-- **Per-round regret decomposition of the bi-level policy** ((EC.41) in the proof of Theorem 1).
With true expected rewards `m`, first-level predictions `r` that are `h/4`-accurate, decisions of
`𝒦_s` beaten by a margin `h`, and second-level predictions `w` with errors `|w_k − m_k| ≤ e_k` on
`𝒦_o`, the regret of `arg max_{Π} w` over the shortlist `Π = {i : r_i ≥ max_j r_j − h/2}` is at most
`∑_{i,j ∈ 𝒦_o} (m_i − m_j) 𝟙{0 < m_i − m_j ≤ e_i + e_j}`. -/
theorem shortlist_margin_majorant {K : ℕ} [NeZero K] (tb : ArgmaxRule K) (htb : IsArgmaxRule tb)
    (m r w e : Fin K → ℝ) (h : ℝ) (Ko Ks : Finset (Fin K)) (hpart : ∀ k, k ∈ Ko ∨ k ∈ Ks)
    (hKs : ∀ k ∈ Ks, ∃ j, m k + h < m j) (hr : ∀ k, |r k - m k| ≤ h / 4)
    (hw : ∀ k ∈ Ko, |w k - m k| ≤ e k) :
    (⨆ k, m k) - m (tb w (Finset.univ.filter (fun i => (⨆ j, r j) - h / 2 ≤ r i))) ≤
      ∑ i ∈ Ko, ∑ j ∈ Ko, (m i - m j) *
        (if 0 < m i - m j ∧ m i - m j ≤ e i + e j then 1 else 0) := by sorry

end GMCPBandit.Regret
