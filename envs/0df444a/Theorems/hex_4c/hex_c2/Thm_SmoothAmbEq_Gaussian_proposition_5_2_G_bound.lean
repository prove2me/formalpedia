-- Prove2me | Theorems.hex_4c.hex_c2.Thm_SmoothAmbEq_Gaussian_proposition_5_2_G_bound
-- name    : SmoothAmbEq.Gaussian.proposition_5_2_G_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T15:43:38.04382+00:00
-- url     : https://prove2.me/theorems/4cc2016b-950c-5069-a8c0-95b265ee924f
-- title:
--   Pathwise bounds on $G_s^2$ in the proof of Proposition 5.2
-- statement:
--   Consider the model of Section 5 with parameters $r$, $\sigma>0$, $k>0$ and horizon $T>0$. In the proof of Proposition 5.2, the exponential moment $\mathbf E[e^{-\delta ke^{r(T-s)}X^{z,\pi}_s}]$ is split as $e^{-\delta ke^{r(T-t)}x}\,G_sH_s$, where $H_s$ is a stochastic exponential and
--   $$G_s^2=\exp\Big\{\int_t^s\Big[-2\delta k e^{r(T-u)}\pi_u(z-r)+2\delta^2k^2e^{2r(T-u)}\pi_u^2\sigma^2\Big]du\Big\},$$
--   with $\pi_u=\pi(u,X^{z,\pi}_u,\beta^z_u)$. This theorem is the pathwise part of that argument, i.e. the two displayed estimates of $G_s^2$ that follow the Cauchy–Schwarz step in that proof.
--
--   **Claim.** Let $\delta>0$, $\varepsilon>0$ and let $C\ge0$ be the constant of the growth condition (5.6). There are constants $C_3,C_4,C_5>0$ with the following property. Let $0\le t<s\le T$, $z\in\mathbb R$, and let $\pi,\beta,X:\mathbb R\to\mathbb R$ be paths with $\beta,X$ continuous on $[t,s]$ and
--   $$|\pi_u|\le C\Big(1+|\beta_u|+\sqrt{\log(1+|X_u|)}\Big),\qquad u\in[t,s].$$
--   Then, with $G_s^2$ as above,
--   $$G_s^2\le C_3\,e^{\varepsilon(s-t)z^2}\exp\Big\{C_4\int_t^s\big[\beta_u^2+\log(1+|X_u|)\big]du\Big\}$$
--   and
--   $$G_s^2\le C_5\Big[e^{2\varepsilon(s-t)z^2}\exp\Big\{2C_4\int_t^s\beta_u^2\,du\Big\}+\frac1{s-t}\int_t^s|X_u|^{2C_4T}\,du+1\Big].$$
--
--   The constants depend only on $\delta,\varepsilon,C$ and the model, not on $t,s,z$ or the paths. Taking expectations, the second bound reduces condition (5.4) for strategies with the growth (5.6) to Lemma C.1 (for the $\beta$ term) and Lemma D.1 (for the moment of $X$). This is how Proposition 5.2 is proved.
--
--   **Formalization Note** Time integrals are interval (Bochner) integrals. If the integrand of $G_s^2$ is not integrable on $[t,s]$, its integral is $0$ and $G_s^2=1$; the bounds still hold. The extra summand $+1$ in the second bound is the one in the last line of the paper's second display.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix D (Proof of Proposition 5.2), p. 38, the two displayed bounds on G_s^2 following the Cauchy-Schwarz estimate (inequalities labelled inequ:G and inequ:G2 in the source), using the growth condition (5.6)

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model

open MeasureTheory Set Filter

namespace SmoothAmbEq.Gaussian

/-- Proof of Proposition 5.2 (Appendix D), the two pathwise estimates for
`G_s² = exp ∫_t^s [-2δk e^{r(T-u)} π_u (z - r) + 2δ²k² e^{2r(T-u)} π_u² σ²] du`:
given `δ, ε > 0` and the constant `C` of the growth condition (5.6), there are `C₃, C₄, C₅ > 0`
such that for all `0 ≤ t < s ≤ T`, all `z`, and all paths `π, β, X` with `β, X` continuous and
`|π_u| ≤ C(1 + |β_u| + √log(1 + |X_u|))` on `[t, s]`,
`G_s² ≤ C₃ e^{ε(s-t)z²} exp(C₄ ∫_t^s [β_u² + log(1 + |X_u|)] du)` and
`G_s² ≤ C₅ [e^{2ε(s-t)z²} exp(2C₄ ∫_t^s β_u² du) + (s-t)⁻¹ ∫_t^s |X_u|^{2C₄T} du + 1]`. -/
theorem proposition_5_2_G_bound (M : Model) (δ ε Cπ : ℝ) (hδ : 0 < δ) (hε : 0 < ε)
    (hC : 0 ≤ Cπ) :
    ∃ C₃ > (0 : ℝ), ∃ C₄ > (0 : ℝ), ∃ C₅ > (0 : ℝ), ∀ t s : ℝ, 0 ≤ t → t < s → s ≤ M.T →
      ∀ z : ℝ, ∀ p b X : ℝ → ℝ, ContinuousOn b (Icc t s) → ContinuousOn X (Icc t s) →
      (∀ u ∈ Icc t s, |p u| ≤ Cπ * (1 + |b u| + Real.sqrt (Real.log (1 + |X u|)))) →
      Real.exp (∫ u in t..s, (-2 * δ * M.k * Real.exp (M.r * (M.T - u)) * p u * (z - M.r)
          + 2 * δ ^ 2 * M.k ^ 2 * Real.exp (2 * M.r * (M.T - u)) * p u ^ 2 * M.σ ^ 2))
        ≤ C₃ * Real.exp (ε * (s - t) * z ^ 2)
            * Real.exp (C₄ * ∫ u in t..s, (b u ^ 2 + Real.log (1 + |X u|))) ∧
      Real.exp (∫ u in t..s, (-2 * δ * M.k * Real.exp (M.r * (M.T - u)) * p u * (z - M.r)
          + 2 * δ ^ 2 * M.k ^ 2 * Real.exp (2 * M.r * (M.T - u)) * p u ^ 2 * M.σ ^ 2))
        ≤ C₅ * (Real.exp (2 * ε * (s - t) * z ^ 2) * Real.exp (2 * C₄ * ∫ u in t..s, b u ^ 2)
            + 1 / (s - t) * (∫ u in t..s, |X u| ^ (2 * C₄ * M.T)) + 1) := by
  sorry

end SmoothAmbEq.Gaussian
