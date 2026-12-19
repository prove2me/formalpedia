-- Prove2me | Theorems.hex_af.hex_be.Thm_AutobidInapprox_thm45_revenue_bound
-- name    : AutobidInapprox.thm45_revenue_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T15:03:18.914524+00:00
-- url     : https://prove2.me/theorems/afbeea5d-9f0e-53d3-b951-314ebe8f5189
-- title:
--   Soundness bound in the proof of Theorem 4.5: revenue at most $3\delta|\mathcal C|+\mathrm{OPT}(\mathcal C)$
-- statement:
--   This is the soundness conclusion of the proof of Theorem 4.5 (p. 33): with the stated choice of parameters, every second-price sequence satisfying the time-average RoS constraints has average revenue at most $3\delta|\mathcal C|+\mathrm{OPT}(\mathcal C)$.
--
--   Let $\delta,\varepsilon>0$, let $d\ge 1$ be the number of variables, $|\Sigma|\ge 1$ the alphabet size, $|\mathcal C|$ the number of clauses and $T\ge 1$ the number of rounds. Set the parameters as in the proof:
--   $$M=\frac2\delta,\qquad \lambda=\frac{2d}{\delta},\qquad K=\frac{\lambda M(|\Sigma|-1)}{\varepsilon},\qquad \eta=\frac{\delta|\mathcal C|}{d(|\Sigma|M+K)}.$$
--   Let $\mathcal T_{\rm sound}$ be a set of at most $T$ sound rounds with $|\mathcal T_{\rm sound}|\ge T(1-2d/\lambda)$ (Corollary 4.4). In each sound round, at most $\mathrm{OPT}(\mathcal C)\ge 0$ clauses contain a label with multiplier at least $2$. Suppose the average revenue satisfies the decomposition (16):
--   $$\frac1T\sum_{t=1}^T\mathrm{Revenue}(\boldsymbol m^{(t)})\le \eta\,d(|\Sigma|M+K)+\Bigl(1-\frac{|\mathcal T_{\rm sound}|}{T}\Bigr)|\mathcal C|+\frac1T\sum_{t\in\mathcal T_{\rm sound}}\mathrm{hit}_t+\frac{2|\mathcal C|}{M}.$$
--   Then
--   $$\frac1T\sum_{t=1}^T\mathrm{Revenue}(\boldsymbol m^{(t)})\ \le\ 3\delta|\mathcal C|+\mathrm{OPT}(\mathcal C).$$
--
--   Combined with the YES case, where an equilibrium has revenue at least $\mathrm{OPT}(\mathcal C)$, and with Feige's MaxCover gap (Theorem 4.2), this yields the factor $e/(e-1)-\varepsilon$ of Theorem 4.5.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.5, pp. 32-33 (bound (16), the parameter choice, and 'This choice guarantees (1/T) sum_t Revenue(m^(t)) <= 3 delta |C| + OPT(C)')

import Mathlib

namespace AutobidInapprox

/-- **Soundness bound of Theorem 4.5** (arXiv:2602.09110v1, proof of Theorem 4.5, p. 33: "This choice
guarantees `(1/T) Σ_t Revenue(m^{(t)}) ≤ 3δ|𝒞| + OPT(𝒞)`"). If the average revenue obeys the
decomposition (16) over a set of sound rounds `T_sound` in which at most `OPT(𝒞) ≥ 0` clauses are hit,
and the parameters are chosen as in the proof (`M = 2/δ`, `λ = 2d/δ`, `K = λM(|Σ|−1)/ε`,
`η = δ|𝒞|/(d(|Σ|M+K))`, `|T_sound| ≥ T(1 − 2d/λ)`), then the average revenue is at most
`3δ|𝒞| + OPT(𝒞)`. -/
theorem thm45_revenue_bound (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (d s nC T : ℕ) (hd : 1 ≤ d)
    (hs : 1 ≤ s) (hT : 1 ≤ T) (M lam K η : ℝ) (hM : M = 2 / δ) (hlam : lam = 2 * d / δ)
    (hK : K = lam * M * (s - 1) / ε) (hη : η = δ * nC / (d * (s * M + K)))
    (Ts : Finset ℕ) (hTsT : (Ts.card : ℝ) ≤ T) (hnS : (T : ℝ) * (1 - 2 * d / lam) ≤ Ts.card)
    (hit : ℕ → ℝ) (OPT : ℝ) (hOPT : 0 ≤ OPT) (hsound : ∀ t ∈ Ts, hit t ≤ OPT)
    (avgRev : ℝ)
    (h16 : avgRev ≤ η * (d * (s * M + K)) + (1 - (Ts.card : ℝ) / T) * nC +
      (1 / (T : ℝ)) * ∑ t ∈ Ts, hit t + 2 * nC / M) :
    avgRev ≤ 3 * δ * nC + OPT := by
  sorry

end AutobidInapprox
