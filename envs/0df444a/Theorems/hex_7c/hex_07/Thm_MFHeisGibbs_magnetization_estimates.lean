-- Prove2me | Theorems.hex_7c.hex_07.Thm_MFHeisGibbs_magnetization_estimates
-- name    : MFHeisGibbs.magnetization_estimates
-- status  : Proved
-- author  : @joaobasso
-- created : 2026-12-11T00:34:59.468846+00:00
-- url     : https://prove2.me/theorems/7c0757bd-2c37-5e74-9a28-b05ab8823dcb
-- title:
--   Thermal magnetization in the mean-field Heisenberg model
-- statement:
--   In the mean-field spin-half Heisenberg model on $n\ge 2$ sites, the longitudinal magnetization $M=S_{\mathrm{tot}}^z$ has zero Gibbs mean for every $\beta\ge0$. Its variance is bounded below by $c_\beta n$ at fixed $0\le\beta<2$ and by $c_\beta n^2$ at fixed $\beta>2$, where $c_\beta>0$ is independent of $n$. At $\beta=2$ its squared KMS norm is at least $n^{3/2}/12288$.
-- source:
--   Raikovich, Mák, Czabán and Gilyén, arXiv:2610.06818, Eqs. (25), (29) and Proposition 4 (magnetization lower bounds). The critical numerical constant comes from the spin-level pairing proof.

import Definitions.hex_f8.hex_e2.Def_MFHeisGibbs_KMS
open Matrix

namespace MFHeisGibbs
theorem magnetization_estimates :
    (∀ (β : ℝ) (n : ℕ), 0 ≤ β → 2 ≤ n → trace (rhoPow β 1 n * Stot n 2) = 0) ∧
    (∀ β : ℝ, 0 ≤ β → β < 2 → ∃ c > 0, ∀ n : ℕ, 2 ≤ n →
      c * (n : ℝ) ≤ gibbsVar β (Stot n 2)) ∧
    (∀ β : ℝ, 2 < β → ∃ c > 0, ∀ n : ℕ, 2 ≤ n →
      c * (n : ℝ) ^ 2 ≤ gibbsVar β (Stot n 2)) ∧
    (∀ n : ℕ, 2 ≤ n → (n : ℝ) ^ (3 / 2 : ℝ) / 12288 ≤ kmsNormSq 2 (Stot n 2)) := by sorry
end MFHeisGibbs
