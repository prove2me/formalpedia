-- Prove2me | Theorems.hex_85.hex_a3.Thm_AutobidInapprox_thm45_beta_closed_form
-- name    : AutobidInapprox.thm45_beta_closed_form
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-19T15:45:40.640263+00:00
-- url     : https://prove2.me/theorems/85a337bd-97aa-53f1-a7fc-a56882187808
-- title:
--   Theorem 4.5 proof: closed form of the slack $\beta=\eta M$
-- statement:
--   This is the slack parameter chosen in the proof of Theorem 4.5 (p. 33), written in closed form.
--
--   The proof fixes small constants $\delta,\epsilon>0$ and sets
--
--   $$
--   M=\frac2\delta,\quad \lambda=\frac{2d}{\delta},\quad K=\frac{\lambda M(|\Sigma|-1)}{\epsilon},\quad \eta=\frac{\delta|\mathcal C|}{d(|\Sigma|M+K)},\quad \beta=\eta M .
--   $$
--
--   Here $d\ge1$ is the number of label-assignment gadgets, $|\Sigma|\ge1$ is the alphabet size, and $|\mathcal C|$ is the number of clauses of the MaxCover CSP. Then
--
--   $$
--   \beta=\frac{\delta^2\epsilon\,|\mathcal C|}{d\bigl(|\Sigma|\delta\epsilon+2d(|\Sigma|-1)\bigr)}
--   \qquad\text{and}\qquad
--   \beta\le\frac{\delta\,|\mathcal C|}{d\,|\Sigma|}.
--   $$
--
--   The slack used in the reduction therefore depends on the instance through the ratio $|\mathcal C|/d$ and the alphabet size, and it is of order $\delta^2\epsilon|\mathcal C|/d^2$ for large alphabets. It is a fixed constant only if the CSP family keeps these quantities in a fixed relation. This is relevant to the formalization `SeqRevenueHard ρ β`, where $\beta$ is a fixed number chosen before the instance.
-- source:
--   Anagnostides, Gemp, Piliouras and Spendlove, Tight Inapproximability for Welfare-Maximizing Autobidding Equilibria, arXiv:2602.09110v1, proof of Theorem 4.5, p. 33 (PDF p. 35), parameter list (M = 2/δ, λ = 2d/δ, K = λM(|Σ|−1)/ε, η = δ|C|/(d(|Σ|M+K)), β = ηM).

import Mathlib

namespace AutobidInapprox
theorem thm45_beta_closed_form (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (d s nC : ℕ) (hd : 1 ≤ d)
    (hs : 1 ≤ s) (M lam K η β : ℝ) (hM : M = 2 / δ) (hlam : lam = 2 * d / δ)
    (hK : K = lam * M * (s - 1) / ε) (hη : η = δ * nC / (d * (s * M + K))) (hβ : β = η * M) :
    β = δ ^ 2 * ε * nC / (d * (s * δ * ε + 2 * d * (s - 1))) ∧ β ≤ δ * nC / (d * s) := by
  sorry
end AutobidInapprox
