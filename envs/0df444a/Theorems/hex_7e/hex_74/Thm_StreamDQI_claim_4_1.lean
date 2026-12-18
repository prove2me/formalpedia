-- Prove2me | Theorems.hex_7e.hex_74.Thm_StreamDQI_claim_4_1
-- name    : StreamDQI.claim_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:38:08.368968+00:00
-- url     : https://prove2.me/theorems/7e74bc66-8c75-53d4-8304-a6faaf883c13
-- title:
--   Claim 4.1 (proof of Theorem 1.5) (p. 18): the unique-decoding projection loses only 2^{−Ω_α(n)} mass
-- statement:
--   Setting of Section 4.1: $0<\alpha<\alpha_\star$, $\lambda\in(0,1/4)$ with $\beta=\tfrac12+\sqrt{\lambda(1-\lambda)}>\alpha$, $\theta=\lambda(1-|\Sigma|^{-2})$, $d=\lfloor n/4\rfloor-1$, $|\Phi\rangle=\Pi_d|\Psi\rangle$. Then $\||\Psi\rangle-|\Phi\rangle\|=\sqrt{1-\|\Phi\|^2}$ for every prime $q\ge3$, $\ell\ge1$ and instance, and there are $c,C>0$ depending only on $\alpha,\lambda$ with $\||\Psi\rangle-|\Phi\rangle\|\le C\,2^{-cn}$.
--
--   Differences from the source:
--   - generalization: a constant λ ∈ (0,1/4), depending only on α, chosen with β > α → every λ ∈ (0,1/4) with β > α, constants depending on α and λ; reason: the paper fixes one such λ for each α; the statement holds for each admissible λ and so for the chosen one
--   - encoding: = 2^{−Ω_α(n)} → ≤ C·2^{−c n} with c, C > 0 depending on α (and λ); reason: definition of Ω_α
-- source:
--   arXiv:2610.01902v2, Claim 4.1, p. 18

import Mathlib
import Definitions.hex_01.hex_ae.Def_StreamDQI_DQIState

set_option autoImplicit false

namespace StreamDQI

/-- **Claim 4.1** (arXiv:2610.01902v2, p. 18). Setting of Section 4.1: `0 < α < α⋆`, a constant
`λ ∈ (0, 1/4)` with `β = 1/2 + √(λ(1 − λ)) > α`, `θ = λ(1 − |Σ|^{−2})`,
`|Ψ⟩ = ⊗_i (√(1 − θ)|0⟩ + √θ |ĥ_i⟩)`, `d = ⌊n/4⌋ − 1` and `|Φ⟩ = Π_d |Ψ⟩`. Then
`‖|Ψ⟩ − |Φ⟩‖ = √(1 − ‖Φ‖²) = 2^{−Ω_α(n)}`: the identity holds for every prime `q ≥ 3`, `ℓ ≥ 1`
and instance, and there are `c, C > 0` depending only on `α, λ` with
`‖|Ψ⟩ − |Φ⟩‖ ≤ C 2^{−c n}`. -/
theorem claim_4_1 (α lam : ℝ) (hα : 0 < α) (hα' : α < alphaStar) (hlam : 0 < lam)
    (hlam' : lam < 1 / 4) (hβ : α < betaOf lam) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (q ℓ : ℕ) [Fact q.Prime], 3 ≤ q → 1 ≤ ℓ →
      ∀ S : Fin (q - 1) → Finset (Sym q ℓ), IsInstance S →
        l2norm (PsiState lam S - PhiState lam S) = Real.sqrt (1 - l2norm (PhiState lam S) ^ 2) ∧
        l2norm (PsiState lam S - PhiState lam S) ≤ C * (2 : ℝ) ^ (-(c * ((q : ℝ) - 1))) := by sorry

end StreamDQI
