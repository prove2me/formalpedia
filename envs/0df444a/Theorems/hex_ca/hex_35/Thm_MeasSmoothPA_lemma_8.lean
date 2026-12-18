-- Prove2me | Theorems.hex_ca.hex_35.Thm_MeasSmoothPA_lemma_8
-- name    : MeasSmoothPA.lemma_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:04:05.95341+00:00
-- url     : https://prove2.me/theorems/ca35ce41-4116-5427-bddf-ae8a7a83acb3
-- title:
--   Lemma 8 — $D_H^\varepsilon=D_0^{\varepsilon,\mathbb M}$, the measured smooth Rényi divergence of order 0
-- statement:
--   **Lemma 8.** For all quantum states $\rho$, all $\sigma\ge0$, and all $\varepsilon\in[0,1)$, the hypothesis testing relative entropy equals the measured smooth Rényi divergence of order $0$:
--   $$D_H^\varepsilon(\rho\|\sigma)=D_0^{\varepsilon,\mathbb M}(\rho\|\sigma)=\sup_{\mathcal M\in\mathbb M}D_0^{\varepsilon,T}(\mathcal M(\rho)\|\mathcal M(\sigma)),\tag{65}$$
--   with $D_0(p\|q)=-\log\sum_{x:p(x)>0}q(x)$ (A2) and order-$0$ smoothing a supremum (17).
--
--   **Formalization Note** The second equality is the definition (27) of $D_0^{\varepsilon,\mathbb M}$ and is stated as a separate conjunct with the supremum written out.
--
--   Differences from the source:
--   - encoding: log and exp to the same, otherwise arbitrary, base → natural logarithm Real.log / ENNReal.log and exponential EReal.exp; reason: every statement is invariant under a change of base (each side scales by the same factor, or the base cancels inside exp(log ·)); p. 6 fixes no base
--   - encoding: divergences and entropies with values in the extended reals → EReal (divergences, entropies, ℓ_ε) and ℝ≥0∞ (Q-quantities, Bures seminorm, error bounds); reason: Lean convention for ±∞; the paper's values ±∞ are represented exactly, and no ⊥ + ⊤ sum arises because the measured divergences of a state are never −∞
-- source:
--   Regula and Tomamichel, Rethinking quantum smooth entropies: Tight one-shot analysis of quantum privacy amplification, arXiv:2603.04493v5, Lemma 8, p. 19

import Mathlib
import Definitions.hex_fc.hex_5a.Def_MeasSmoothPA_Basic
import Definitions.hex_d1.hex_27.Def_MeasSmoothPA_Divergences

open Matrix
open scoped Kronecker ComplexOrder ENNReal

namespace MeasSmoothPA

/-- **Lemma 8** (Regula–Tomamichel, arXiv:2603.04493v5, Lemma 8, p. 19; restated with proof as (A1),
p. 48). For all quantum states `ρ`, all `σ ≥ 0` and all `ε ∈ [0, 1)`, the hypothesis testing relative
entropy equals the measured smooth Rényi divergence of order 0:
`D_H^ε(ρ‖σ) = D_0^{ε,𝕄}(ρ‖σ) = sup_{ℳ ∈ 𝕄} D_0^{ε,T}(ℳ(ρ)‖ℳ(σ))`, where
`D_0(p‖q) = -log Σ_{x : p(x) > 0} q(x)` (A2) and order-0 smoothing is a supremum (17). -/
theorem lemma_8 {d : Type*} [Fintype d] [DecidableEq d] (ρ σ : Matrix d d ℂ)
    (hρ : IsState ρ) (hσ : σ.PosSemidef) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    DH ε ρ σ = D0εM ε ρ σ ∧
      D0εM ε ρ σ = ⨆ (n : ℕ) (M : Fin n → Matrix d d ℂ) (_ : IsPOVM M),
        cD0T ε (measMap M ρ) (measMap M σ) := by sorry

end MeasSmoothPA
