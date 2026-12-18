-- Prove2me | Theorems.hex_92.hex_4c.Thm_MixedTomoReduction_theorem_6_4
-- name    : MixedTomoReduction.theorem_6_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:23.049637+00:00
-- url     : https://prove2.me/theorems/924cdf87-91a1-5efb-9a32-84403a5bfe37
-- title:
--   Second moment of $\mathrm{Mix}^+(\mathcal A_{\mathrm{GPS}})$ with $\mathbf E[\ell(\lambda)]/n^2\cdot\mathrm{SWAP}$
-- statement:
--   Let $n\ge1$ and let $\rho\in\mathbb C^{d\times d}$ be a mixed state. For the output $\hat\rho^{\boldsymbol\lambda}_v$ of $\mathrm{Mix}^+(\mathcal A_{\mathrm{GPS}})$ there is $\mathrm{Lower}_\rho\in\mathrm{SoS}(d)$ with
--   $$\mathbf E[\hat\rho^{\boldsymbol\lambda}_v\otimes\hat\rho^{\boldsymbol\lambda}_v]=\frac{n-1}{n}\rho^{\otimes2}+\frac1n(\rho\otimes I_d+I_d\otimes\rho)\cdot\mathrm{SWAP}+\frac{\mathbf E[\ell(\boldsymbol\lambda)]}{n^2}\,\mathrm{SWAP}-\mathrm{Lower}_\rho,$$
--   where $\boldsymbol\lambda$ is the outcome of weak Schur sampling on $\rho^{\otimes n}$.
--
--   This matches the second moment of the debiased Keyl algorithm [PSW25].
--
--   Differences from the source:
--   - generalization: the fixed Schur transforms U^d_Schur and U^ℓ_Schur → every SchurTransform d n and every family of SchurTransforms ℓ n; reason: the proofs use only Schur–Weyl duality and that κ_λ is real orthogonal; the paper's transform is one SchurTransform
--   - generalization: n copies of a rank-r state (context of Section 6) → every mixed state ρ; reason: Mix⁺ purifies to dimension ℓ(λ) and never uses r
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 39, Theorem 6.4

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Theorem 6.4 (p. 39): the second moment of `Mix⁺(A_GPS)`, with `E[ℓ(λ)]/n² · SWAP`.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem theorem_6_4 (d n : ℕ) (hn : 1 ≤ n) (T : SchurTransform d n)
    (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n) (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    ∃ Lower ∈ SoS (Fin d),
      mixPlusMean T Tℓ ρ (fun _ v => tensor2 (traceB1 (gpsEst n v)) (traceB1 (gpsEst n v))) =
        (((n : ℂ) - 1) / n) • tensor2 ρ ρ +
          ((n : ℂ)⁻¹) • ((tensor2 ρ 1 + tensor2 1 ρ) * swapOp (Fin d)) +
          ((expectedHeight T ρ : ℂ) / (n : ℂ) ^ 2) • swapOp (Fin d) - Lower := by sorry

end MixedTomoReduction
