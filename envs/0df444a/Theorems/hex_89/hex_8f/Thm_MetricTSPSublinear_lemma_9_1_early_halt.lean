-- Prove2me | Theorems.hex_89.hex_8f.Thm_MetricTSPSublinear_lemma_9_1_early_halt
-- name    : MetricTSPSublinear.lemma_9_1_early_halt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T19:44:52.047163+00:00
-- url     : https://prove2.me/theorems/898f3c73-5bdc-55ff-b118-e438288696a2
-- title:
--   Lemma 9.1: the early-return estimate $\widehat L=K(S)$ meets both guarantees
-- statement:
--   The early-return case in the proof of **Lemma 9.1** of Azarmehr–Behnezhad. During terminal refinement (Section 5.2), "If, at any point, $K(S)>(1+\varepsilon)\widehat M/2$, we already have the required certificate that $K$ is large. In this case, the algorithm may return with $\widehat L=K(S)$ and stop." The proof of Lemma 9.1 notes: "If the algorithm halts during terminal refinement, the lemma is satisfied since $(1+\varepsilon)\widehat M/2\le K(S)\le K$."
--
--   In the implementation (Section 9.4), the returned value is the value $K_{\mathrm{est}}$ of a feasible dual solution for the terminal metric, which is at most $K(S)$.
--
--   **Setting.** Reals $K_{\mathrm{est}},K(S),K,\widehat M\ge0,\varepsilon\ge0,M$ with
--
--   1. $K_{\mathrm{est}}\le K(S)$ (the returned value is certified by a feasible dual);
--   2. $K(S)\le K$ (Corollary 5.4);
--   3. $K_{\mathrm{est}}>(1+\varepsilon)\widehat M/2$ (the early-return condition).
--
--   **Claim.** The returned estimate $\widehat L=K_{\mathrm{est}}$ satisfies both guarantees of Lemma 9.1:
--   $$0\le\widehat L\le K,\qquad\text{and}\qquad D=M-K\le\varepsilon M\ \Longrightarrow\ \widehat L\ge\frac{1+\varepsilon}{2}\,\widehat M .$$
--   In fact the second bound holds unconditionally.
-- source:
--   Azarmehr, Behnezhad, Metric TSP in Sublinear Time: Breaking Two Approximation, arXiv:2611.04283, Section 5.2 (p.16) and Section 9.3, proof of Lemma 9.1 (p.42)

import Mathlib

namespace MetricTSPSublinear

theorem lemma_9_1_early_halt (Kest KS K Mhat ε M : ℝ) (hM : 0 ≤ Mhat) (hε : 0 ≤ ε)
    (hcert : Kest ≤ KS) (hcor : KS ≤ K) (hhalt : (1 + ε) * Mhat / 2 < Kest) :
    0 ≤ Kest ∧ Kest ≤ K ∧ (M - K ≤ ε * M → (1 + ε) / 2 * Mhat ≤ Kest) := by sorry

end MetricTSPSublinear
