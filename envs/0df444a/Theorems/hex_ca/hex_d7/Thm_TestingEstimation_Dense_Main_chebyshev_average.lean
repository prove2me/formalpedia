-- Prove2me | Theorems.hex_ca.hex_d7.Thm_TestingEstimation_Dense_Main_chebyshev_average
-- name    : TestingEstimation.Dense.Main.chebyshev_average
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T02:52:21.245457+00:00
-- url     : https://prove2.me/theorems/cad7bbd9-e752-4713-b207-191a8b33a303
-- title:
--   Chebyshev bound for an average of independent samples
-- statement:
--   Let $R$ be a finite nonempty set, $Y:R\to[0,1]$, $T\ge1$ and $\delta>0$. Draw $\omega_1,\dots,\omega_T$ independently and uniformly from $R$ and let $\mu=\mathbb E\,Y$ be the uniform average of $Y$ over $R$. Then
--
--   $$\Pr\Big[\Big|\frac1T\sum_{i=1}^T Y(\omega_i)-\mu\Big|>\delta\Big]\le\frac{1}{4T\delta^2}.$$
--
--   This is the Chebyshev step in the proof of Theorem 2 (with $T=\lceil432\varepsilon^{-2}\rceil$ independent sample optima and $\delta=\varepsilon/24$).
-- source:
--   Paper: Carenini, Kushnir, Seth, Shapira, Testing Implies Distance Estimation with Polynomial Loss (STOC 2027 submission #583), proof of Theorem 2, pp. 16-17 (The algorithm; Correctness for n > N_0; Query complexity).

import Definitions.hex_0a.hex_66.Def_TestingEstimation_Dense_CSP

noncomputable section
open TestingEstimation.Dense
attribute [local instance] Classical.propDecidable

namespace TestingEstimation.Dense.Main

theorem chebyshev_average {R : Type} [Fintype R] [Nonempty R] (T : ℕ) (hT : 0 < T)
    (Y : R → ℝ) (hY : ∀ r, 0 ≤ Y r ∧ Y r ≤ 1) (δ : ℝ) (hδ : 0 < δ) :
    mean (fun ω : Fin T → R =>
      if δ < |(∑ i, Y (ω i)) / T - mean Y| then (1:ℝ) else 0) ≤ 1 / (4 * T * δ^2) := by sorry

end TestingEstimation.Dense.Main
