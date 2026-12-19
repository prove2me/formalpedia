-- Prove2me | Theorems.hex_67.hex_01.Thm_AutobidInapprox_thm45_revenue_bound_slack
-- name    : AutobidInapprox.thm45_revenue_bound_slack
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T01:22:37.825787+00:00
-- url     : https://prove2.me/theorems/6701ee44-a2b4-5a95-b35a-00a5f16342f2
-- title:
--   Theorem 4.5 revenue bound with label RoS slack: $4\delta|\mathcal C|+\mathrm{OPT}(\mathcal C)$
-- statement:
--   This is the concluding parameter step of the proof of Theorem 4.5, corrected to include the RoS slack of the label autobidders in the revenue decomposition (16).
--
--   **Setting.** The CSP has $d\ge1$ variables over an alphabet of size $|\Sigma|=s\ge1$ and $|\mathcal C|$ clauses. Let $\mathcal T_{\mathrm{sound}}\subseteq[T]$ be a set of rounds with $|\mathcal T_{\mathrm{sound}}|\le T$ and $|\mathcal T_{\mathrm{sound}}|\ge T(1-2d/\lambda)$ (Corollary 4.4). For $t\in\mathcal T_{\mathrm{sound}}$ let $h_t\le\mathrm{OPT}(\mathcal C)$ be the number of clauses hit in round $t$, where $\mathrm{OPT}(\mathcal C)\ge0$. The parameters are those of the source:
--   $$
--   M=\frac2\delta,\quad \lambda=\frac{2d}{\delta},\quad K=\frac{\lambda M(s-1)}{\epsilon},\quad \eta=\frac{\delta|\mathcal C|}{d(sM+K)},\quad \beta=\eta M .
--   $$
--
--   **Statement.** Suppose the average revenue satisfies the corrected decomposition
--   $$
--   \frac1T\sum_{t=1}^T\mathrm{Revenue}(m^{(t)}) \le \eta\,d(sM+K) + d\,s\,\beta + \Big(1-\frac{|\mathcal T_{\mathrm{sound}}|}{T}\Big)|\mathcal C| + \frac1T\sum_{t\in\mathcal T_{\mathrm{sound}}} h_t + \frac{2|\mathcal C|}{M}.
--   $$
--   Then
--   $$
--   \frac1T\sum_{t=1}^T\mathrm{Revenue}(m^{(t)}) \le 4\delta|\mathcal C| + \mathrm{OPT}(\mathcal C).
--   $$
--
--   The extra term $d\,s\,\beta$ is the total RoS slack of the $d|\Sigma|$ label autobidders: by `label_gadget_seq_revenue_bound` each label gadget yields revenue at most $\eta(sM+K)+s\beta$. The source's bound (16) omits this term, and `label_gadget_seq_revenue_bound_tight` shows it is attained at the source's parameters. With the slack included, the constant $3\delta$ of the source becomes $4\delta$. Since $\delta>0$ is an arbitrary constant, the conclusion of Theorem 4.5 is unchanged.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.5 (pp. 32-33): decomposition (16) and parameter choice; Corollary 4.4 (p. 20)

import Mathlib

noncomputable section

namespace AutobidInapprox

/-- **Theorem 4.5 revenue bound with the label-gadget RoS slack** (arXiv:2602.09110v1, proof of
Theorem 4.5, pp. 32-33, bound (16) and the parameter choice). If the first term of (16) is enlarged
by the RoS slack `d·|Σ|·β` of the `d|Σ|` label autobidders, with the source's `β = ηM`, the source's
parameters still give an average revenue of at most `4δ|C| + OPT(C)` (instead of `3δ|C| + OPT(C)`). -/
theorem thm45_revenue_bound_slack (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (d s nC T : ℕ) (hd : 1 ≤ d)
    (hs : 1 ≤ s) (hT : 1 ≤ T) (M lam K η β : ℝ) (hM : M = 2 / δ) (hlam : lam = 2 * d / δ)
    (hK : K = lam * M * (s - 1) / ε) (hη : η = δ * nC / (d * (s * M + K))) (hβ : β = η * M)
    (Ts : Finset ℕ) (hTsT : (Ts.card : ℝ) ≤ T) (hnS : (T : ℝ) * (1 - 2 * d / lam) ≤ Ts.card)
    (hit : ℕ → ℝ) (OPT : ℝ) (hOPT : 0 ≤ OPT) (hsound : ∀ t ∈ Ts, hit t ≤ OPT)
    (avgRev : ℝ)
    (h16 : avgRev ≤ η * (d * (s * M + K)) + d * s * β + (1 - (Ts.card : ℝ) / T) * nC +
      (1 / (T : ℝ)) * ∑ t ∈ Ts, hit t + 2 * nC / M) :
    avgRev ≤ 4 * δ * nC + OPT := by
  sorry

end AutobidInapprox
