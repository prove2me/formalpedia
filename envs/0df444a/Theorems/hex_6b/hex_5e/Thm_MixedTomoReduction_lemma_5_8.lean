-- Prove2me | Theorems.hex_6b.hex_5e.Thm_MixedTomoReduction_lemma_5_8
-- name    : MixedTomoReduction.lemma_5_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:40:18.945085+00:00
-- url     : https://prove2.me/theorems/6b5e90f2-51eb-589f-bf2e-3e3d519b0382
-- title:
--   Second moment of the GPS estimator on a symmetric state
-- statement:
--   Let $n,d\ge1$ and let $\psi_{\mathrm{sym}}$ be a mixed state on $\vee^n\mathbb C^d$. If $|v\rangle$ is the outcome of Hayashi's measurement on $\psi_{\mathrm{sym}}$, then there is $\mathrm{Lower}_{\psi_{\mathrm{sym}}}\in\mathrm{SoS}(d)$ with
--   $$\mathbf E[\hat\sigma_v\otimes\hat\sigma_v]=\frac{n-1}{n}(\psi_{\mathrm{sym}})_{1,2}+\frac1n\big((\psi_{\mathrm{sym}})_1\otimes I+I\otimes(\psi_{\mathrm{sym}})_1\big)\cdot\mathrm{SWAP}+\frac1{n^2}\,\mathrm{SWAP}-\mathrm{Lower}_{\psi_{\mathrm{sym}}} .$$
--
--   This is the general second-moment formula from which Theorems 1.5, 1.7 and 6.4 follow.
--
--   Differences from the source:
--   - encoding: ψ_sym a mixed state on ∨ⁿℂᵈ → a density matrix with Π_sym ψ = ψ; reason: equivalent for PSD operators
--   - encoding: (n−1)/n · (ψ_sym)_{1,2}, undefined for n = 1 → the Lean term is 0 at n = 1 (coefficient 0); reason: the coefficient vanishes, so the formula is the same at n = 1
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 34, Lemma 5.8

import Mathlib
import Definitions.hex_d2.hex_e1.Def_MixedTomoReduction_Estimators

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Lemma 5.8 (p. 34): the second moment of `σ̂_v` on a symmetric state, remainder in `SoS(d)`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem lemma_5_8 (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) (ψ : Op (Word (Fin d) n))
    (hψ : IsSymState n ψ) :
    ∃ Lower ∈ SoS (Fin d),
      hayashiMean n ψ (fun v => tensor2 (gpsEst n v) (gpsEst n v)) =
        (((n : ℂ) - 1) / n) • marginal 2 ψ +
          ((n : ℂ)⁻¹) • ((tensor2 (marginal1 ψ) 1 + tensor2 1 (marginal1 ψ)) * swapOp (Fin d)) +
          (((n : ℂ) ^ 2)⁻¹) • swapOp (Fin d) - Lower := by sorry

end MixedTomoReduction
