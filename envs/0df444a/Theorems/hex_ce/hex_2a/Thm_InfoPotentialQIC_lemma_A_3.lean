-- Prove2me | Theorems.hex_ce.hex_2a.Thm_InfoPotentialQIC_lemma_A_3
-- name    : InfoPotentialQIC.lemma_A_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:21:07.023374+00:00
-- url     : https://prove2.me/theorems/ce2a9a15-fe3b-57f7-9f07-296e59697c83
-- title:
--   Lemma A.3 — closed form of $F_u$ for pure conditional states
-- statement:
--   Let $\tilde\rho_{TQ}=\sum_xw_x|x\rangle\langle x|_T\otimes P_x$ with $P_x=|v_x\rangle\langle v_x|$ pure states and $(w_x)$ a probability distribution, $\tilde\alpha_T=\sum_xw_x|x\rangle\langle x|_T$ and $\tilde\rho_Q=\sum_xw_xP_x$. For every $u>0$,
--   $$F_u(\tilde\rho_{TQ},\tilde\alpha_T\otimes\tilde\rho_Q)=\frac{u+1}u\operatorname{Tr}\tilde\rho_Q(I-\tilde\rho_Q)(I+u\tilde\rho_Q)^{-1}.$$
--   If $\tilde\rho_Q$ is a qubit state and $d=\det\tilde\rho_Q$, this equals $\varphi_u(d)=\frac{(u+1)(u+2)}u\cdot\frac d{1+u+u^2d}$.
--
--   Differences from the source:
--   - encoding: Tr ρ̃_Q(I − ρ̃_Q)(I + uρ̃_Q)⁻¹ and d = det ρ̃_Q → their real parts; 'qubit state' as a two-element index set Q; reason: both are real for the density operator ρ̃_Q; I + uρ̃_Q is invertible for u > 0
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Lemma A.3, p. 29

import Mathlib
import Definitions.hex_3f.hex_8e.Def_InfoPotentialQIC_Reduced

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

namespace InfoPotentialQIC

/-- Yao and Zhou, arXiv:2609.39328v2, Lemma A.3, p. 29. Let
`ρ̃_TQ = Σ_x w_x |x⟩⟨x|_T ⊗ P_x` with `P_x = |v_x⟩⟨v_x|` pure and `(w_x)` a probability distribution,
`α̃_T = Σ_x w_x |x⟩⟨x|_T`, `ρ̃_Q = Σ_x w_x P_x`. For every `u > 0`,
`F_u(ρ̃_TQ, α̃_T ⊗ ρ̃_Q) = ((u + 1)/u) Tr ρ̃_Q (I − ρ̃_Q)(I + u ρ̃_Q)⁻¹`; if `ρ̃_Q` is a qubit state and
`d = det ρ̃_Q`, this equals `φ_u(d) = ((u + 1)(u + 2)/u) · d/(1 + u + u² d)`. -/
theorem lemma_A_3 {X Q : Type} [Fintype X] [DecidableEq X] [Fintype Q] [DecidableEq Q]
    (w : X → ℝ) (hw : IsDist w) (v : X → Q → ℂ) (hv : ∀ x, IsUnitVec (v x)) (u : ℝ)
    (hu : 0 < u) :
    Fu u (cqState w (fun x => pureDM (v x)))
        (Matrix.diagonal (fun x => (w x : ℂ)) ⊗ₖ ∑ x, (w x : ℂ) • pureDM (v x)) =
      (u + 1) / u * (Matrix.trace ((∑ x, (w x : ℂ) • pureDM (v x)) *
        (1 - ∑ x, (w x : ℂ) • pureDM (v x)) *
        (1 + (u : ℂ) • ∑ x, (w x : ℂ) • pureDM (v x))⁻¹)).re ∧
    (Fintype.card Q = 2 →
      (u + 1) / u * (Matrix.trace ((∑ x, (w x : ℂ) • pureDM (v x)) *
        (1 - ∑ x, (w x : ℂ) • pureDM (v x)) *
        (1 + (u : ℂ) • ∑ x, (w x : ℂ) • pureDM (v x))⁻¹)).re =
      phiU u (Matrix.det (∑ x, (w x : ℂ) • pureDM (v x))).re) := by sorry

end InfoPotentialQIC
