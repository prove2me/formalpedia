-- Prove2me | Theorems.hex_bc.hex_c8.Thm_GaussEITomo_lemma_7
-- name    : GaussEITomo.lemma_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T04:57:42.655915+00:00
-- url     : https://prove2.me/theorems/bcc8f377-5d07-5c86-9901-b75e0b1804a8
-- title:
--   Lemma 7 — covariance derivative at a diagonal Gaussian state: $\le\frac{1+\sqrt3}{2}\|(D+\mathbb 1)^{-1/2}X(D+\mathbb 1)^{-1/2}\|_1$
-- statement:
--   Let $D=\mathrm{diag}(d_1,d_1,\dots,d_n,d_n)$ with all $d_j\ge1$ and let $X$ be a real matrix such that the Gaussian states $\rho(D+\alpha X,0)$ exist for $\alpha\in[0,\alpha_0)$ (resp. $\alpha\in(-\alpha_0,\alpha_0)$), $\alpha_0>0$. Then $\alpha\mapsto\rho(D+\alpha X,0)$ has a trace-norm derivative at $\alpha=0$ from the right (resp. two-sided), and
--
--   $$\Big\|\frac{\partial}{\partial\alpha}\rho(D+\alpha X,0)\Big|_{\alpha=0}\Big\|_1=\frac14\Big\|\sum_{k,\ell=1}^{2n}(\Omega X\Omega^{\mathsf T})_{k\ell}[\hat R_k,[\hat R_\ell,\rho(D,0)]]\Big\|_1\le\frac{1+\sqrt3}{2}\big\|(D+\mathbb 1)^{-1/2}X(D+\mathbb 1)^{-1/2}\big\|_1 .$$
--
--   Differences from the source:
--   - reading: $D=\mathbb 1_2\otimes d$, $d\ge1$ → $D=\bigoplus_j\mathrm{diag}(d_j,d_j)$ with every $d_j\ge1$; reason: the interleaved form (S19) of the diagonal covariance, as in Lemma 6
--   - reading: $\partial_\alpha\rho(D+\alpha X,0)|_{\alpha=0}$ (two-sided, domain unstated) → the right derivative whenever the family exists on $[0,\alpha_0)$, and the two-sided derivative whenever it exists on $(-\alpha_0,\alpha_0)$; reason: $\rho(D+\alpha X,0)$ is defined only where $D+\alpha X$ is a covariance matrix; at $d_j=1$ (vacuum modes) a direction may leave the state space for $\alpha<0$
--   - encoding: $\rho(D+\alpha X,0)$, double commutators, $\|\cdot\|_1$ → density operators with `GaussianAt` moments; commutators of Fock matrices; nuclear norm in $[0,\infty]$; the derivative's existence is asserted; reason: same objects
-- source:
--   Bittel, Mele, Eisert, Mele, Energy-independent tomography of Gaussian states, arXiv:2508.14979v2, Lemma 7, p. 17, Eq. (S43)

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_b8.hex_de.Def_GaussEITomo_Fock

open scoped ENNReal
open QAlgorithms.Papers.Independent.Dependency50.P33 (State traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)

namespace GaussEITomo

/-- **Lemma 7 (perturbation bound: covariance matrix).** arXiv:2508.14979v2, Lemma 7, p. 17, Eq. (S43).

Let `D = diag(d₁, d₁, …, dₙ, dₙ)` with every `d_j ≥ 1` and let `X` be a direction such that the
Gaussian states `ρ(D + αX, 0)` exist for `α` in `[0, α₀)` (clause 1) or in `(−α₀, α₀)` (clause 2),
`α₀ > 0`. Then the trace-norm derivative at `α = 0` exists (from the right, resp. two-sided) and
`‖∂_α ρ(D + αX, 0)|_{α=0}‖₁ = ¼ ‖∑_{k,ℓ} (ΩXΩᵀ)_{kℓ} [R̂_k, [R̂_ℓ, ρ(D, 0)]]‖₁
  ≤ ((1 + √3)/2) ‖(D + 𝟙)^{−1/2} X (D + 𝟙)^{−1/2}‖₁`.

**Formalization Note.** `f α` is any density operator with `GaussianAt (f α) 0 (D + αX)` on the
stated range (so `D + αX` is a covariance matrix there, and `X` is symmetric). When some `d_j = 1`
(e.g. the vacuum) a perturbation may leave the state space on one side, so the family is in
general only defined for `α ≥ 0` and the derivative is one-sided; the two-sided claim is made
whenever the family is defined on a neighbourhood of `0`. `D = 𝟙₂ ⊗ d` is read as
`⊕_j diag(d_j, d_j)`. -/
theorem lemma_7 (n : ℕ) (d : Fin n → ℝ) (hd : ∀ j, 1 ≤ d j) (X : OscillatorCovariance (Fin n)) :
    (∀ α₀ : ℝ, 0 < α₀ → ∀ f : ℝ → State (Occupation (Fin n)),
      (∀ α ∈ Set.Ico 0 α₀, GaussianAt (f α).coefficients 0 (pairDiag d + α • X)) →
      ∃ Δ, HasTraceNormRightDeriv (fun α => (f α).coefficients) Δ ∧
        traceSize Δ = traceSize ((1 / 4 : ℂ) • ∑ k, ∑ l,
          (((Omega (Fin n) * X * (Omega (Fin n)).transpose) k l : ℝ) : ℂ) •
            kcomm (quadOp k) (kcomm (quadOp l) (f 0).coefficients)) ∧
        traceSize Δ ≤ ENNReal.ofReal ((1 + Real.sqrt 3) / 2 *
          trNorm (invSqrt (pairDiag d + 1) * X * invSqrt (pairDiag d + 1)))) ∧
    (∀ α₀ : ℝ, 0 < α₀ → ∀ f : ℝ → State (Occupation (Fin n)),
      (∀ α ∈ Set.Ioo (-α₀) α₀, GaussianAt (f α).coefficients 0 (pairDiag d + α • X)) →
      ∃ Δ, HasTraceNormDeriv (fun α => (f α).coefficients) Δ ∧
        traceSize Δ = traceSize ((1 / 4 : ℂ) • ∑ k, ∑ l,
          (((Omega (Fin n) * X * (Omega (Fin n)).transpose) k l : ℝ) : ℂ) •
            kcomm (quadOp k) (kcomm (quadOp l) (f 0).coefficients)) ∧
        traceSize Δ ≤ ENNReal.ofReal ((1 + Real.sqrt 3) / 2 *
          trNorm (invSqrt (pairDiag d + 1) * X * invSqrt (pairDiag d + 1)))) := by sorry

end GaussEITomo
