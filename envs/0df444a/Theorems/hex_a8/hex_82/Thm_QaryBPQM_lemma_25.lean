-- Prove2me | Theorems.hex_a8.hex_82.Thm_QaryBPQM_lemma_25
-- name    : QaryBPQM.lemma_25
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:50.068427+00:00
-- url     : https://prove2.me/theorems/a8823124-6abd-5add-afe9-50b5de08bebb
-- title:
--   Lemma 25 — fidelity bounds for combining heralded mixtures
-- statement:
--   Let $q\ge2$ and let
--   $$W^{(1)}_H(j)=\sum_{x_1\in X_1}p^{(1)}_{x_1}W^{(1)}_{x_1}(j)\otimes|x_1\rangle\langle x_1|,\qquad W^{(2)}_H(j)=\sum_{x_2\in X_2}p^{(2)}_{x_2}W^{(2)}_{x_2}(j)\otimes|x_2\rangle\langle x_2|\qquad(j\in[q])$$
--   be heralded mixtures of symmetric $q$-ary PSCs over finite alphabets $X_1,X_2$ (each $p^{(i)}$ a probability distribution, each $W^{(i)}_{x_i}$ a symmetric $q$-ary PSC). Then
--   $$F\big(W^{(1)}_H\circledast W^{(2)}_H\big)\le(q-1)\,F\big(W^{(1)}_H\big)F\big(W^{(2)}_H\big),$$
--   $$F\big(W^{(1)}_H\boxplus W^{(2)}_H\big)\le F\big(W^{(1)}_H\big)+F\big(W^{(2)}_H\big)+(q-1)\,F\big(W^{(1)}_H\big)F\big(W^{(2)}_H\big).$$
--
--   Here $F$ is the general root-fidelity channel fidelity and $\boxplus,\circledast$ are Definitions 10–11 applied to the mixed outputs. Heralded mixtures are what BPQM passes along a factor graph, so these are the fidelity recursions for a whole BPQM decoding tree.
--
--   Differences from the source:
--   - generalization: q prime ("we restrict our analysis to prime q for simplicity", PDF p. 2) → every integer q ≥ 2; reason: no proof in the paper uses primality (the update rules rely only on the DFT diagonalization, PDF p. 2); every prime satisfies q ≥ 2, so the Lean statement specializes to the source
--   - encoding: Definition 24: components W_x on the output space of W_H → all components ψ^x share one finite output space ℂ^κ; herald register ℂ^X with its standard basis; reason: the sum Σ_x p_x W_x(j) ⊗ |x⟩⟨x| in Definition 24 requires a common space; any orthonormal herald basis is unitarily equivalent to the standard one
--   - encoding: [W^{(1)}_H ⊛ W^{(2)}_H](j), [W^{(1)}_H ⊞ W^{(2)}_H](l) on registers Q1 X1 Q2 X2 → Kronecker products on (κ1 × X1) × (κ2 × X2); reason: Definitions 10–11 applied verbatim to the full outputs; the order of tensor factors does not change F
-- source:
--   A. Mandal, H. D. Pfister, Belief Propagation with Quantum Messages for Symmetric Q-ary Pure-State Channels, arXiv:2601.21330v1, Lemma 25 (Appendix G, PDF pp. 19–20)

import Mathlib
import Definitions.hex_16.hex_a0.Def_QaryBPQM_Basic
import Definitions.hex_d9.hex_f9.Def_QaryBPQM_Measures
import Definitions.hex_5c.hex_f7.Def_QaryBPQM_Combining

namespace QaryBPQM

open Finset
open scoped Kronecker Matrix InnerProductSpace

/-- arXiv:2601.21330v1, Lemma 25 (Appendix G, PDF pp. 19–20): for two heralded mixtures
`W^{(i)}_H(j) = Σ_{x_i ∈ X_i} p^{(i)}_{x_i} W^{(i)}_{x_i}(j) ⊗ |x_i⟩⟨x_i|` of symmetric q-ary PSCs over
finite alphabets `X₁, X₂`,
`F(W^{(1)}_H ⊛ W^{(2)}_H) ≤ (q − 1) F(W^{(1)}_H) F(W^{(2)}_H)` and
`F(W^{(1)}_H ⊞ W^{(2)}_H) ≤ F(W^{(1)}_H) + F(W^{(2)}_H) + (q − 1) F(W^{(1)}_H) F(W^{(2)}_H)`. -/
theorem lemma_25 {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    {κ₁ κ₂ X₁ X₂ : Type} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    [Fintype X₁] [DecidableEq X₁] [Fintype X₂] [DecidableEq X₂]
    (p₁ : X₁ → ℝ) (ψ₁ : X₁ → ZMod q → EuclideanSpace ℂ κ₁)
    (p₂ : X₂ → ℝ) (ψ₂ : X₂ → ZMod q → EuclideanSpace ℂ κ₂)
    (hH₁ : IsHeraldedSymMix p₁ ψ₁) (hH₂ : IsHeraldedSymMix p₂ ψ₂) :
    chanFid (bitComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂)) ≤
        ((q : ℝ) - 1) * chanFid (heraldOut p₁ ψ₁) * chanFid (heraldOut p₂ ψ₂) ∧
    chanFid (checkComb (heraldOut p₁ ψ₁) (heraldOut p₂ ψ₂)) ≤
        chanFid (heraldOut p₁ ψ₁) + chanFid (heraldOut p₂ ψ₂) +
          ((q : ℝ) - 1) * chanFid (heraldOut p₁ ψ₁) * chanFid (heraldOut p₂ ψ₂) := by sorry

end QaryBPQM
