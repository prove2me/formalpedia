-- Prove2me | Theorems.hex_b2.hex_79.Thm_AutobidInapprox_sound_rounds_average
-- name    : AutobidInapprox.sound_rounds_average
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T12:39:03.387409+00:00
-- url     : https://prove2.me/theorems/b27922ff-cb80-5fe6-9fab-ad3ec0636c51
-- title:
--   Averaging over sound rounds in the proof of Theorem 4.5
-- statement:
--   This is the averaging step in the proof of Theorem 4.5 (pp. 32-33). It combines the soundness of each sound round with the lower bound on the number of sound rounds from Corollary 4.4 to bound the clause part of the revenue estimate (16).
--
--   Let $T\ge 1$ be the number of rounds, and let $\mathcal T_{\rm sound}$ be a set of sound rounds with $|\mathcal T_{\rm sound}|\le T$. For each round $t$, let $\mathrm{hit}_t$ be the number of clauses $C$ that contain a label $(i,\sigma)$ with multiplier $m^{(t)}_{i,\sigma}\ge 2$. Let $|\mathcal C|\ge 0$ be the number of clauses, $\mathrm{OPT}(\mathcal C)$ the maximum number of simultaneously satisfiable clauses, $d\in\mathbb N$ the number of variables, and $\lambda>0$. Assume:
--
--   1. in every sound round, $\mathrm{hit}_t\le\mathrm{OPT}(\mathcal C)$;
--
--   2. Corollary 4.4 holds: $|\mathcal T_{\rm sound}|\ge T\,(1-2d/\lambda)$.
--
--   Then
--   $$\Bigl(1-\frac{|\mathcal T_{\rm sound}|}{T}\Bigr)|\mathcal C|+\frac1T\sum_{t\in\mathcal T_{\rm sound}}\mathrm{hit}_t\ \le\ \frac{2d\,|\mathcal C|}{\lambda}+\max\{\mathrm{OPT}(\mathcal C),0\}.$$
--
--   The left-hand side is the clause contribution to the average revenue in (16). Adding the label-gadget term $\eta\,d(|\Sigma|M+K)$ and the term $2|\mathcal C|/M$ yields the paper's bound $\eta\,d(|\Sigma|M+K)+2d|\mathcal C|/\lambda+2|\mathcal C|/M+\mathrm{OPT}(\mathcal C)$, which the choice of parameters turns into $3\delta|\mathcal C|+\mathrm{OPT}(\mathcal C)$. Since $\mathrm{OPT}(\mathcal C)\ge 0$ in the application, the maximum is just $\mathrm{OPT}(\mathcal C)$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.5, pp. 32-33 (bounding (16) by eta(d(|Sigma|M+K)) + 2d|C|/lambda + 2|C|/M + OPT(C) via Corollary 4.4)

import Mathlib

namespace AutobidInapprox

/-- **Averaging over sound rounds** (arXiv:2602.09110v1, proof of Theorem 4.5, pp. 32-33, the step
bounding (16)). If in every sound round `t ∈ T_sound` the number of clauses hit by an active label is
at most `OPT(C)`, and Corollary 4.4 gives `|T_sound| ≥ T(1 − 2d/λ)`, then
`(1 − |T_sound|/T)|C| + (1/T) Σ_{t ∈ T_sound} hit_t ≤ 2d|C|/λ + max(OPT(C), 0)`. -/
theorem sound_rounds_average (T d : ℕ) (hT : 1 ≤ T) (Ts : Finset ℕ) (hit : ℕ → ℝ)
    (nC OPT lam : ℝ) (hnC : 0 ≤ nC) (hlam : 0 < lam)
    (hsound : ∀ t ∈ Ts, hit t ≤ OPT) (hcard : (Ts.card : ℝ) ≤ T)
    (hTs : (T : ℝ) * (1 - 2 * d / lam) ≤ Ts.card) :
    (1 - (Ts.card : ℝ) / T) * nC + (1 / (T : ℝ)) * ∑ t ∈ Ts, hit t ≤
      2 * d * nC / lam + max OPT 0 := by
  sorry

end AutobidInapprox
