-- Prove2me | Theorems.hex_65.hex_44.Thm_InfoPotentialQIC_lemma_6_1
-- name    : InfoPotentialQIC.lemma_6_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:22.628308+00:00
-- url     : https://prove2.me/theorems/65449f66-2c48-5bcf-acac-01fcc060c0f2
-- title:
--   Lemma 6.1 — Uhlmann alignment with $1-F\le I(X:B)$
-- statement:
--   Let $X$ be uniform on $\{0,1\}$ and let $B$ encode $x$ as the density operator $\omega_x$; let $|\psi_0\rangle_{AB}$, $|\psi_1\rangle_{AB}$ be purifications of $\omega_0,\omega_1$ and $v=I(X:B)$ (the mutual information of $\tfrac12|0\rangle\langle0|\otimes\omega_0+\tfrac12|1\rangle\langle1|\otimes\omega_1$, in bits). There is a unitary $U_A$ on $A$ such that $\langle\psi_0|(U_A\otimes I_B)|\psi_1\rangle=F(\omega_0,\omega_1)\in[0,1]$ and $\||\psi_0\rangle-(U_A\otimes I_B)|\psi_1\rangle\|_2\le\sqrt{2v}$; in particular $1-\langle\psi_0|(U_A\otimes I_B)|\psi_1\rangle\le v$.
--
--   Differences from the source:
--   - reading: log (base unspecified) in S, I, QIC (Definition 2.1) → log₂ (bits); reason: Lemma 6.1 (1 − F ≤ I(X:B)) is false in nats (orthogonal pure states give 1 > ln 2); all statements are consistent in bits, the paper's convention for qubit counts
--   - encoding: 1 − ⟨ψ₀|(U_A ⊗ I)|ψ₁⟩ ≤ v → 1 − Re⟨ψ₀|(U_A ⊗ I)|ψ₁⟩ ≤ v; reason: the overlap is real by the first conclusion
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma 6.1, p. 19

import Mathlib
import Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma 6.1, p. 19. Let `X` be uniform on `{0, 1}`, `B` encode
`x` as `ω_x`, `|ψ₀⟩_AB`, `|ψ₁⟩_AB` purifications of `ω₀`, `ω₁`, and `v = I(X : B)` (bits). There is
a unitary `U_A` on `A` with `⟨ψ₀|(U_A ⊗ I_B)|ψ₁⟩ = F(ω₀, ω₁) ∈ [0, 1]` and
`‖|ψ₀⟩ − (U_A ⊗ I_B)|ψ₁⟩‖₂ ≤ √(2v)`; in particular `1 − ⟨ψ₀|(U_A ⊗ I_B)|ψ₁⟩ ≤ v`. -/
theorem lemma_6_1 {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ω₀ ω₁ : Matrix B B ℂ) (h₀ : IsDensity ω₀) (h₁ : IsDensity ω₁) (ψ₀ ψ₁ : A × B → ℂ)
    (hψ₀ : IsUnitVec ψ₀) (hψ₁ : IsUnitVec ψ₁) (hp₀ : ptraceL (pureDM ψ₀) = ω₀)
    (hp₁ : ptraceL (pureDM ψ₁) = ω₁) :
    ∃ U : Matrix A A ℂ, IsUnitaryMat U ∧
      braket ψ₀ (applyLocal U 1 ψ₁) = (rootFidelity ω₀ ω₁ : ℂ) ∧
      0 ≤ rootFidelity ω₀ ω₁ ∧ rootFidelity ω₀ ω₁ ≤ 1 ∧
      vnorm (ψ₀ - applyLocal U 1 ψ₁) ≤
        Real.sqrt (2 * mutualInfo (cqState (fun _ : Bool => (1 / 2 : ℝ))
          (fun x => if x then ω₁ else ω₀))) ∧
      1 - (braket ψ₀ (applyLocal U 1 ψ₁)).re ≤
        mutualInfo (cqState (fun _ : Bool => (1 / 2 : ℝ)) (fun x => if x then ω₁ else ω₀)) := by sorry

end InfoPotentialQIC
