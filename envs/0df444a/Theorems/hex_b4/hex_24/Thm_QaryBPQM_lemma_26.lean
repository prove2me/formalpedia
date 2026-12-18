-- Prove2me | Theorems.hex_b4.hex_24.Thm_QaryBPQM_lemma_26
-- name    : QaryBPQM.lemma_26
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:28.828479+00:00
-- url     : https://prove2.me/theorems/b4245d2d-9f1e-5c26-bad0-47fa32da2212
-- title:
--   Lemma 26 — Holevo information of the bit-node combination of heralded mixtures
-- statement:
--   Let $q\ge2$ and let
--   $$W^{(1)}_H(j)=\sum_{x_1\in X_1}p^{(1)}_{x_1}W^{(1)}_{x_1}(j)\otimes|x_1\rangle\langle x_1|,\qquad W^{(2)}_H(j)=\sum_{x_2\in X_2}p^{(2)}_{x_2}W^{(2)}_{x_2}(j)\otimes|x_2\rangle\langle x_2|$$
--   be heralded mixtures of symmetric $q$-ary PSCs over finite alphabets, where $W^{(i)}_{x_i}$ has eigen list $\lambda^{(i)}_{x_i}$ and normalized eigen list $\mu^{(i)}_{x_i}=\lambda^{(i)}_{x_i}/q$. Then
--   $$I\big(W^{(1)}_H\circledast W^{(2)}_H\big)=\mathbb E_{x_1,x_2}\Big[H\big(\mu^{(1)}_{x_1}*\mu^{(2)}_{x_2}\big)\Big]=\sum_{x_1,x_2}p^{(1)}_{x_1}p^{(2)}_{x_2}\,H\big(\mu^{(1)}_{x_1}*\mu^{(2)}_{x_2}\big).$$
--
--   This is the closed-form bit-node Holevo update used by density evolution on heralded mixtures.
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - encoding: Definition 24: components W_x on the output space of W_H → all components ψ^x share one finite output space ℂ^κ; herald register ℂ^X with its standard basis; reason: the sum Σ_x p_x W_x(j) ⊗ |x⟩⟨x| in Definition 24 requires a common space; any orthonormal herald basis is unitarily equivalent to the standard one
--   - encoding: "with Gram matrix G and eigen list λ" → a real list λ : ZMod q → ℝ with HasEigenList ψ λ (λ_m = Σ_j g_j ω^{jm} for every m); reason: the eigen list of a Gram matrix is real, so every symmetric PSC has exactly one such λ; the hypothesis names it and excludes nothing
--   - encoding: [W^{(1)}_H ⊛ W^{(2)}_H](j) on registers Q1 X1 Q2 X2 → Kronecker product W^{(1)}_H(j) ⊗ W^{(2)}_H(j) on (κ1 × X1) × (κ2 × X2); reason: Definition 11 applied verbatim to the full outputs
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Lemma 26 (Appendix G, PDF p. 20)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Lemma 26 (Appendix G, PDF p. 20): for heralded mixtures
`W^{(i)}_H(j) = Σ_{x_i ∈ X_i} p^{(i)}_{x_i} W^{(i)}_{x_i}(j) ⊗ |x_i⟩⟨x_i|` of symmetric q-ary PSCs whose
components have eigen lists `λ^{(i)}_{x_i}`,
`I(W^{(1)}_H ⊛ W^{(2)}_H) = E_{x₁,x₂}[H(μ^{(1)}_{x₁} ∗ μ^{(2)}_{x₂})]`, `μ = λ/q`. -/
theorem lemma_26 {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {κ₁ κ₂ X₁ X₂ : Type} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    (p₁ : X₁ → ℝ) (ψ₁ : X₁ → ZMod q → EuclideanSpace ℂ κ₁)
    (p₂ : X₂ → ℝ) (ψ₂ : X₂ → ZMod q → EuclideanSpace ℂ κ₂)
    (hH₁ : IsHeraldedSymMix p₁ ψ₁) (hH₂ : IsHeraldedSymMix p₂ ψ₂)
    (lam₁ : X₁ → ZMod q → ℝ) (lam₂ : X₂ → ZMod q → ℝ)
    (hlam₁ : ∀ x, HasEigenList (ψ₁ x) (lam₁ x)) (hlam₂ : ∀ x, HasEigenList (ψ₂ x) (lam₂ x)) :
    holevo (bitComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂)) =
      ∑ x₁ : X₁, ∑ x₂ : X₂,
        p₁ x₁ * p₂ x₂ * shannon (cconv (normEigen (lam₁ x₁)) (normEigen (lam₂ x₂))) := by sorry

end QaryBPQM
