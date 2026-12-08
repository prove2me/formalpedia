-- Prove2me | Theorems.hex_7e.hex_c9.Thm_HamSimLCU_lemma_6
-- name    : HamSimLCU.lemma_6
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:24.087329+00:00
-- url     : https://prove2.me/theorems/7ec90634-15d0-5e65-81f7-c192f3455da1
-- title:
--   Lemma 6 — $\kappa\ge2^{-1/2}e^{-2k(1+\log(\eta)/2-\gamma)-\log(k^{5/2})}$ for Definition 1's coefficients
-- statement:
--   If $k>0$ and $2k^2\le e^{2\gamma(k+1)}$, then the coefficients (17) of Definition 1 satisfy
--   $$\kappa=\Sigma_+/\Sigma_-\ge2^{-1/2}e^{-2k(1+\log(\eta)/2-\gamma)-\log(k^{5/2})}.$$
--   The bound being positive, the statement includes $\Sigma_->0$.
--
--   Differences from the source:
--   - generalization: γ with e^{γ(k+1)} an integer (Definition 1) → every real γ with 2k² ≤ e^{2γ(k+1)}; reason: the proof uses only this inequality; the integer case is a special case
--   - encoding: κ defined for M_{k,χ} as in Theorem 3 → kappa (coeff17 k γ); reason: κ depends only on the coefficients (17), which do not depend on χ or S_χ
-- source:
--   A. M. Childs, N. Wiebe, Hamiltonian Simulation Using Linear Combinations of Unitary Operations, arXiv:1202.5822v1, Lemma 6, p. 7

import Mathlib
import Definitions.hex_85.hex_45.Def_HamSimLCU_MultiProduct

/-!
# Lemma 6 (arXiv:1202.5822v1, p. 7)

For the coefficients of Definition 1, if `2k² ≤ e^{2γ(k+1)}` and `k > 0`, then
`κ = Σ₊/Σ₋ ≥ 2^{−1/2} e^{−2k(1 + log(η)/2 − γ) − log(k^{5/2})}`.
-/

namespace HamSimLCU

theorem lemma_6 (k : ℕ) (hk : 0 < k) (γ : ℝ)
    (hγ : 2 * (k : ℝ) ^ 2 ≤ Real.exp (2 * γ * ((k : ℝ) + 1))) :
    (2 : ℝ) ^ (-(1 : ℝ) / 2) *
        Real.exp (-2 * k * (1 + Real.log eta / 2 - γ) - Real.log ((k : ℝ) ^ ((5 : ℝ) / 2))) ≤
      kappa (coeff17 k γ) := by sorry

end HamSimLCU
