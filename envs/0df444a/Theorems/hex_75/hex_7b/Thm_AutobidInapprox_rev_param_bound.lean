-- Prove2me | Theorems.hex_75.hex_7b.Thm_AutobidInapprox_rev_param_bound
-- name    : AutobidInapprox.rev_param_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-18T11:25:08.424153+00:00
-- url     : https://prove2.me/theorems/757b50aa-4756-5157-90f2-41614f41302e
-- title:
--   Parameter choice in the proof of Theorem 4.5
-- statement:
--   This is the parameter choice in the proof of Theorem 4.5.
--
--   Let $\delta,\varepsilon>0$, and let $d\ge1$ (variables), $|\Sigma|\ge1$ (labels), $|\mathcal C|$ (clauses) and $T\ge1$ (rounds) be integers. Set
--   $$M=\frac2\delta,\qquad \lambda=\frac{2d}{\delta},\qquad K=\frac{\lambda M(|\Sigma|-1)}{\varepsilon},\qquad \eta=\frac{\delta|\mathcal C|}{d(|\Sigma|M+K)}.$$
--   Suppose the number of sound rounds satisfies $|T_{\rm sound}|\ge T(1-2d/\lambda)$, as guaranteed by Corollary 4.4. Then the error terms of the revenue bound (16) satisfy
--   $$\eta\,d(|\Sigma|M+K)+\Bigl(1-\frac{|T_{\rm sound}|}{T}\Bigr)|\mathcal C|+\frac{2|\mathcal C|}{M}\;\le\;3\delta|\mathcal C|.$$
--
--   Each of the three terms is at most $\delta|\mathcal C|$. Together with the soundness bound $\sum_C\bigvee_{(i,\sigma)\in C}[m_{i,\sigma}\ge2]\le\mathrm{OPT}(\mathcal C)$, this gives the average-revenue bound $3\delta|\mathcal C|+\mathrm{OPT}(\mathcal C)$.
-- source:
--   Anagnostides, Gemp, Piliouras, Spendlove, arXiv:2602.09110v1, proof of Theorem 4.5, p. 33 (parameter list and the bound 3δ|C| + OPT(C))

import Mathlib

namespace AutobidInapprox
/-- **Parameter choice in the proof of Theorem 4.5** (arXiv:2602.09110v1, p. 33). With
`M = 2/δ`, `λ = 2d/δ`, `K = λM(|Σ| − 1)/ε`, `η = δ|𝒞|/(d(|Σ|M + K))`, and a set of sound rounds of
size at least `T(1 − 2d/λ)` (Corollary 4.4), the error terms of the revenue bound (16) add up to at
most `3δ|𝒞|`. -/
theorem rev_param_bound (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (d s nC T nS : ℕ) (hd : 1 ≤ d)
    (hs : 1 ≤ s) (hT : 1 ≤ T) (M lam K η : ℝ) (hM : M = 2 / δ) (hlam : lam = 2 * d / δ)
    (hK : K = lam * M * (s - 1) / ε) (hη : η = δ * nC / (d * (s * M + K)))
    (hnS : (T : ℝ) * (1 - 2 * d / lam) ≤ nS) :
    η * (d * (s * M + K)) + (1 - (nS : ℝ) / T) * nC + 2 * nC / M ≤ 3 * δ * nC := by sorry

end AutobidInapprox
