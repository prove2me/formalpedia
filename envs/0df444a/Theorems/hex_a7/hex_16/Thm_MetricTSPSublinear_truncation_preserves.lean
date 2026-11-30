-- Prove2me | Theorems.hex_a7.hex_16.Thm_MetricTSPSublinear_truncation_preserves
-- name    : MetricTSPSublinear.truncation_preserves
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T16:22:26.866527+00:00
-- url     : https://prove2.me/theorems/a7165757-cf08-5c83-b547-b16b29f776fe
-- title:
--   Final estimate: truncating $\widehat\mu_H$ to $[0,U^*/2]$ keeps its guarantee
-- statement:
--   The truncation step in the **Final Estimate $\widehat\tau$** paragraph of Section 9.2.2 of Azarmehr–Behnezhad: "For one execution of the peeling and RGMM phases, define $Z=|N(I)|+2\widehat\mu_H$. We truncate $\widehat\mu_H$ to $[0,U^*/2]$. This preserves the guarantees of $\widehat\mu_H$, while bounding $Z$ by $2U^*$."
--
--   **Setting.**
--
--   1. $\mu=\mu(H)$ is the maximum matching size of the peeled graph, with $0\le\mu\le U^*/2$: the double cover has at most $U^*$ segment copies.
--   2. $\widehat\mu$ satisfies the guarantee of Claim 9.10, $\mu/2-e\le\widehat\mu\le\mu$, with additive error $e$ ($e=\varepsilon U^*/16$ in the paper).
--   3. $N=|N(I)|$ satisfies $0\le N\le U^*$.
--   4. The truncated estimate is $c=\min\big(\max(\widehat\mu,0),\,U^*/2\big)$.
--
--   **Claim.**
--
--   1. The truncation preserves the guarantee: $\mu/2-e\le c\le\mu$.
--   2. $0\le c\le U^*/2$.
--   3. $Z=N+2c$ satisfies $0\le Z\le2U^*$.
--
--   The range bound $0\le Z\le2U^*$ is what makes the Hoeffding argument of `final_estimate_concentration` applicable.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 9.2.2, paragraph 'Final Estimate' (p.40)

import Mathlib

namespace MetricTSPSublinear

theorem truncation_preserves (μ μhat err Ustar N : ℝ) (hμ0 : 0 ≤ μ) (hμU : μ ≤ Ustar / 2)
    (hlo : μ / 2 - err ≤ μhat) (hhi : μhat ≤ μ) (hN : 0 ≤ N ∧ N ≤ Ustar) :
    let c := min (max μhat 0) (Ustar / 2)
    (μ / 2 - err ≤ c ∧ c ≤ μ) ∧ (0 ≤ c ∧ c ≤ Ustar / 2) ∧ (0 ≤ N + 2 * c ∧ N + 2 * c ≤ 2 * Ustar) := by sorry

end MetricTSPSublinear
