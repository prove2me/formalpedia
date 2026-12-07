-- Prove2me | Theorems.hex_7c.hex_81.Thm_MixedTomoReduction_corollary_A_5
-- name    : MixedTomoReduction.corollary_A_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:42:39.235004+00:00
-- url     : https://prove2.me/theorems/7c81c27b-c1ce-5f1e-855f-45a6acfcc1bf
-- title:
--   $\mathrm{Mix}^+(\mathcal A_{\mathrm{GPS}})$ is weak Schur sampling followed by a rank-$\ell(\lambda)$ Hilbert–Schmidt PGM
-- statement:
--   Let $n\ge1$, let $\rho\in\mathbb C^{d\times d}$ be a mixed state, and run $\mathrm{Mix}^+(\mathcal A_{\mathrm{GPS}})$ on $\rho^{\otimes n}$, recording the outcome $\boldsymbol\lambda$ of weak Schur sampling and the measured mixed state $\sigma=\operatorname{tr}_2|v\rangle\langle v|$. For every $\lambda$ and every $\mu^{d,\ell(\lambda)}_{\mathrm{HS}}$-measurable set $X$,
--   $$\Pr\big[\boldsymbol\lambda=\lambda,\ \sigma\in X\big]=\Pr_{\mathrm{WSS}}[\boldsymbol\lambda=\lambda]\cdot\Pr_{\mathrm{PGM}}^{d,\ell(\lambda)}\big[\sigma\in X\mid\rho|_\lambda\big],$$
--   where $\rho|_\lambda$ is the post-measurement state of weak Schur sampling and $\Pr^{d,\ell}_{\mathrm{PGM}}$ is the pretty good measurement over the rank-$\ell$ Hilbert–Schmidt measure. That is, $\mathrm{Mix}^+(\mathcal A_{\mathrm{GPS}})$ implements weak Schur sampling and, conditioned on $\lambda$, a PGM over the rank-$\ell(\lambda)$ Hilbert–Schmidt measure.
--
--   Differences from the source:
--   - generalization: the fixed Schur transforms U^d_Schur and U^ℓ_Schur → every SchurTransform d n and every family of SchurTransforms ℓ n; reason: the proofs use only Schur–Weyl duality and that κ_λ is real orthogonal; the paper's transform is one SchurTransform
--   - reading: "implements weak Schur sampling, and, conditioned on λ, followed by a PGM over the rank-ℓ(λ) Hilbert–Schmidt measure" → on inputs ρ^{⊗n}: for every λ and every μ^{d,ℓ(λ)}_HS-null-measurable X, Pr[λ = λ, σ ∈ X] = Pr_WSS[λ] · Re Pr_PGM^{d,ℓ(λ)}[σ ∈ X | U†ρ|_λ U]; reason: Mix⁺ is defined on n copies of ρ (Figure 11); the joint law is the formal content of "implements"
-- source:
--   Pelecanos, Spilecki, Tang, Wright, Mixed state tomography reduces to pure state tomography, arXiv:2511.15806v1, p. 46, Corollary A.5

import Mathlib
import Definitions.hex_0f.hex_63.Def_MixedTomoReduction_Schur

open Matrix MeasureTheory MixedCloning.Optimal
open scoped Matrix ComplexConjugate ComplexOrder

namespace MixedTomoReduction

/-- Corollary A.5 (p. 46): `Mix⁺(A_GPS)` is weak Schur sampling followed, given `λ`, by the PGM over the
rank-`ℓ(λ)` Hilbert–Schmidt measure.
Pelecanos, Spilecki, Tang, Wright, arXiv:2511.15806v1. -/
theorem corollary_A_5 (d n : ℕ) (hn : 1 ≤ n) (T : SchurTransform d n)
    (Tℓ : ∀ ℓ : ℕ, SchurTransform ℓ n) (ρ : Op (Fin d)) (hρ : QAlgorithms.IsDensityMatrix ρ)
    (L : PartIdx n d) (X : Set (Op (Fin d))) (hX : NullMeasurableSet X (hsMeasure d (height L.val))) :
    wssProb T (tensorPower n ρ) L *
        ((hayashiLaw n (tauState T Tℓ ρ L)) {v | traceB1 (pure v) ∈ X}).toReal =
      wssProb T (tensorPower n ρ) L *
        (pgmProb d (height L.val) n (T.U.conjTranspose * postWSS T ρ L * T.U) X).re := by sorry

end MixedTomoReduction
