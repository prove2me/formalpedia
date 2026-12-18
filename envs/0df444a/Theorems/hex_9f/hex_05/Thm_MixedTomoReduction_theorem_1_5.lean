-- Prove2me | Theorems.hex_9f.hex_05.Thm_MixedTomoReduction_theorem_1_5
-- name    : MixedTomoReduction.theorem_1_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:37.079563+00:00
-- url     : https://prove2.me/theorems/9f059294-643a-5605-b6a5-911f234e70b6
-- title:
--   Moments of the Grier–Pashayan–Schaeffer estimator
-- statement:
--   Let $n,d\ge1$ and let $\sigma=|\psi\rangle\langle\psi|$ be a pure state of $\mathbb C^d$. Let $\hat\sigma_v$ be the output of $\mathcal A_{\mathrm{GPS}}$ (Hayashi's measurement, then $\hat\sigma_v=\frac{d+n}{n}|v\rangle\langle v|-\frac1nI_d$) on $\sigma^{\otimes n}$. Then $\mathbf E\hat\sigma_v=\sigma$, and there is $\mathrm{Lower}_\sigma\in\mathrm{SoS}(d)$ with
--   $$\mathbf E[\hat\sigma_v\otimes\hat\sigma_v]=\frac{n-1}{n}\sigma\otimes\sigma+\frac1n(\sigma\otimes I_d+I_d\otimes\sigma)\cdot\mathrm{SWAP}+\frac1{n^2}\,\mathrm{SWAP}-\mathrm{Lower}_\sigma .$$
--
--   This is the variance formula of the unbiased pure-state estimator that the reduction lifts to mixed states.
--
--   Differences from the source: none.
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 7, Theorem 1.5 (restated as Corollary 5.9, p. 35)

import Mathlib
import Definitions.hex_d2.hex_e1.Def_MixedTomoReduction_Estimators

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Theorem 1.5 (p. 7): moments of the Grier–Pashayan–Schaeffer estimator on a pure state.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem theorem_1_5 (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (ψ : Fin d → ℂ) (hψ : IsUnitVec ψ) :
    hayashiMean n (tensorPower n (pure ψ)) (gpsEst n) = pure ψ ∧
    ∃ Lower ∈ SoS (Fin d),
      hayashiMean n (tensorPower n (pure ψ)) (fun v => tensor2 (gpsEst n v) (gpsEst n v)) =
        (((n : ℂ) - 1) / n) • tensor2 (pure ψ) (pure ψ) +
          ((n : ℂ)⁻¹) • ((tensor2 (pure ψ) 1 + tensor2 1 (pure ψ)) * swapOp (Fin d)) +
          (((n : ℂ) ^ 2)⁻¹) • swapOp (Fin d) - Lower := by sorry

end MixedTomoReduction
