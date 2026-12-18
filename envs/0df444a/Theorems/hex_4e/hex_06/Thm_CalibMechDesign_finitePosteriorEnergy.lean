-- Prove2me | Theorems.hex_4e.hex_06.Thm_CalibMechDesign_finitePosteriorEnergy
-- name    : CalibMechDesign.finitePosteriorEnergy
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:41:19.902647+00:00
-- url     : https://prove2.me/theorems/4e068021-6584-5bd5-a75a-425c2974528e
-- title:
--   A finite-prefix posterior variance and covariance estimate
-- statement:
--   Suppose $X$ is a fine history with law $w$, $H=\pi(X)$ its prefix with law $m$, and $q(H)=E[p(X)\mid H]$. The increase $\Delta$ in the second moment of these posteriors equals the mean-square update:
--   $$\Delta=\mathbb E[p(X)^2]-\mathbb E[q(H)^2]=\mathbb E[(p(X)-q(H))^2].$$
--   For any $|Y|\le1$ and $\delta>0$, twice $\delta$ times the sum over prefixes of the absolute joint mass of $(p-q)Y$ on that prefix is at most $\Delta+\delta^2$. This controls the residual dependence of occupation statistics on the state.
-- source:
--   Doval and Smolin, Calibrated Mechanism Design, https://arxiv.org/pdf/2512.17858v2, Appendix C.2.1, necessity proof of Theorem 4, pp. 49–53, comparison of the current and subsequent posterior in (C.25)–(C.26). Finite-prefix second-moment formulation.

import Mathlib
open Finset Classical

theorem CalibMechDesign.finitePosteriorEnergy {X H : Type*} [Fintype X] [Fintype H] (w : X → ℝ) (hw : w ∈ stdSimplex ℝ X)
    (π : X → H) (p : X → ℝ) (q : H → ℝ) (m : H → ℝ)
    (hm : ∀ h, ∑ x, (if π x = h then w x else 0) = m h)
    (hb : ∀ h, ∑ x, (if π x = h then w x*p x else 0) = m h*q h) :
    let Δ := (∑ x, w x*(p x)^2) - ∑ h, m h*(q h)^2
    (∑ x, w x*(p x-q (π x))^2) = Δ ∧ 0 ≤ Δ ∧
      ∀ (Y : X → ℝ), (∀ x, |Y x| ≤ 1) → ∀ δ : ℝ, 0 < δ →
        (2*δ)*(∑ h, |∑ x, if π x = h then w x*(p x-q h)*Y x else 0|) ≤ Δ+δ^2 := by sorry
