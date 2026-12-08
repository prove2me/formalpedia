-- Prove2me | Theorems.hex_d6.hex_6a.Thm_InfoPotentialQIC_lemma_3_8
-- name    : InfoPotentialQIC.lemma_3_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:18:34.667945+00:00
-- url     : https://prove2.me/theorems/d66a9bac-a946-5c5d-98aa-85ec39173364
-- title:
--   Lemma 3.8 — stability of $\sqrt{g_u}$ along a path of purifications
-- statement:
--   Fix a positive definite reference state $\alpha_T$. There is a constant $C_{T,\alpha}$, depending only on $T$ and $\alpha_T$, such that the following holds for all finite registers $K,C,E$: let $t\mapsto|\chi(t)\rangle_{TKCE}$, $t\in[t_0,t_1]$, be a continuously differentiable path of unit vectors, $\rho(t)=\operatorname{Tr}_E|\chi(t)\rangle\langle\chi(t)|$, $\sigma(t)=\alpha_T\otimes\rho_{KC}(t)$, $\rho^-=\operatorname{Tr}_C\rho$, $\sigma^-=\operatorname{Tr}_C\sigma$ and $g_u(t)=F_u(\rho(t),\sigma(t))-F_u(\rho^-(t),\sigma^-(t))$. Then for every $u\in[1,2]$,
--   $$\big|\sqrt{g_u(t_1)}-\sqrt{g_u(t_0)}\big|\le C_{T,\alpha}\int_{t_0}^{t_1}\|\chi'(t)\|_2\,dt.$$
--
--   Differences from the source:
--   - encoding: continuously differentiable path on [t₀, t₁], χ′ → `ContDiffOn ℝ 1 χ (Icc t₀ t₁)` with values in `EuclideanSpace`, and `deriv χ` in the integral; reason: on the open interval deriv χ is the derivative; the endpoints have measure zero
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma 3.8, p. 13

import Mathlib
import Definitions.hex_ff.hex_d9.Def_InfoPotentialQIC_Potential

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma 3.8, pp. 13–14. Fix a positive definite reference
`α_T`. There is a constant `C_{T,α}`, depending only on `T` and `α_T`, such that for every
continuously differentiable path `t ↦ |χ(t)⟩_{TKCE}`, `t ∈ [t₀, t₁]`, of unit vectors, with
`ρ(t) = Tr_E |χ(t)⟩⟨χ(t)|`, `σ(t) = α_T ⊗ ρ_KC(t)`, `ρ⁻ = Tr_C ρ`, `σ⁻ = Tr_C σ` and
`g_u(t) = F_u(ρ(t), σ(t)) − F_u(ρ⁻(t), σ⁻(t))`, for every `u ∈ [1, 2]`:
`|√g_u(t₁) − √g_u(t₀)| ≤ C_{T,α} ∫_{t₀}^{t₁} ‖χ′(t)‖₂ dt`. -/
theorem lemma_3_8 (T : Type) [Fintype T] [DecidableEq T] (α : Matrix T T ℂ)
    (hα : IsPosDefDensity α) :
    ∃ CT : ℝ, ∀ (K C E : Type) [Fintype K] [DecidableEq K] [Fintype C] [DecidableEq C]
      [Fintype E] [DecidableEq E] (t₀ t₁ : ℝ), t₀ ≤ t₁ →
      ∀ χ : ℝ → EuclideanSpace ℂ ((T × (K × C)) × E),
        ContDiffOn ℝ 1 χ (Set.Icc t₀ t₁) → (∀ t ∈ Set.Icc t₀ t₁, ‖χ t‖ = 1) →
        ∀ u ∈ Set.Icc (1 : ℝ) 2,
          |Real.sqrt (Fu u (reduce (fun p => χ t₁ p)) (α ⊗ₖ ptraceL (reduce (fun p => χ t₁ p))) -
              Fu u (traceC (reduce (fun p => χ t₁ p)))
                (traceC (α ⊗ₖ ptraceL (reduce (fun p => χ t₁ p))))) -
            Real.sqrt (Fu u (reduce (fun p => χ t₀ p)) (α ⊗ₖ ptraceL (reduce (fun p => χ t₀ p))) -
              Fu u (traceC (reduce (fun p => χ t₀ p)))
                (traceC (α ⊗ₖ ptraceL (reduce (fun p => χ t₀ p)))))| ≤
            CT * ∫ t in t₀..t₁, ‖deriv χ t‖ := by sorry

end InfoPotentialQIC
