-- Prove2me | Theorems.hex_81.hex_2a.Thm_MetricTSPSublinear_claim_8_15_msf_charging
-- name    : MetricTSPSublinear.claim_8_15_msf_charging
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:11:48.251313+00:00
-- url     : https://prove2.me/theorems/812a0878-f53e-4a8d-b833-2c332f74ef46
-- title:
--   Claim 8.15: $\sum_{P\text{ interval}}m_P\le2M$ (each MST edge charged by at most two cells)
-- statement:
--   The charging step in the proof of **Claim 8.15** of Azarmehr–Behnezhad: "We use the MST to construct a collection of port-rooted spanning forests for all the interval cells. For each such cell $P$, keep all MST edges with both endpoints in $V_P$ … For each component, choose one MST edge $(u,v)$ with $u$ in the component and $v\notin V_P$ … Connect $u$ to this port at cost $d_C(q_u,p)\le d_C(q_u,q_v)\le d(u,v)$ … Each original MST edge contributes to at most two cells, one for each endpoint, giving $\sum_{P\text{ interval}}m_P\le2M$."
--
--   **Setting.**
--
--   1. $E$ is the finite set of MST edges, written as pairs $(u,v)$, with nonnegative weights $w(e)$ and total weight $M=\sum_{e\in E}w(e)$.
--   2. Every vertex $v$ lies in a cell $\mathrm{cell}(v)$, and $\mathcal I$ is a finite set of cells (the interval cells).
--   3. For each $P\in\mathcal I$, the port-rooted MSF weight $m_P$ is bounded by the weight of the MST edges having an endpoint in $P$:
--   $$m_P\ \le\ \sum_{e=(u,v)\in E:\ \mathrm{cell}(u)=P\ \text{or}\ \mathrm{cell}(v)=P}w(e).$$
--   This holds because the constructed forest uses only such edges, each at cost at most its weight.
--
--   **Claim.**
--   $$\sum_{P\in\mathcal I}m_P\ \le\ 2M .$$
--
--   It follows that at most $2M/(Q\ell)$ interval cells are MSF-heavy (`claim_8_15_contracted_length`).
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 8.2, proof of Claim 8.15, MSF-heavy cells (p.33)

import Mathlib

namespace MetricTSPSublinear

theorem claim_8_15_msf_charging {V κ : Type} [Fintype κ] [DecidableEq κ] (E : Finset (V × V)) (w : V × V → ℝ)
    (hw : ∀ e, 0 ≤ w e) (cell : V → κ) (I : Finset κ) (m : κ → ℝ)
    (hm : ∀ P ∈ I, m P ≤ ∑ e ∈ E, if cell e.1 = P ∨ cell e.2 = P then w e else 0) :
    ∑ P ∈ I, m P ≤ 2 * ∑ e ∈ E, w e := by sorry

end MetricTSPSublinear
