-- Prove2me | Theorems.hex_81.hex_92.Thm_SublinearPauli_Fidelity_loewner_tensor_power
-- name    : SublinearPauli.Fidelity.loewner_tensor_power
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:06:02.895901+00:00
-- url     : https://prove2.me/theorems/8192ccad-f3f8-5d8b-a8fc-d2b3bd678e84
-- title:
--   Tensor powers preserve the Loewner order
-- statement:
--   Let $\alpha$ be a finite set and $M_1,M_2$ real symmetric $\alpha\times\alpha$ matrices with $0\preceq M_1\preceq M_2$ (that is, $M_1$ and $M_2-M_1$ are positive semidefinite). Then for every $N$ and every vector $v$ indexed by $\alpha^N$,
--
--   $$\sum_{Q,Q'\in\alpha^N}v(Q)v(Q')\prod_{j=1}^NM_1(Q_j,Q'_j)\le\sum_{Q,Q'\in\alpha^N}v(Q)v(Q')\prod_{j=1}^NM_2(Q_j,Q'_j),$$
--
--   i.e. $M_1^{\otimes N}\preceq M_2^{\otimes N}$. In the paper this transfers the single-qubit comparison of Lemma 3 to the $N$-qubit Pauli graph.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Sublinear Copies Suffice for Fidelity Estimation with Pauli Measurements, STOC 2027 submission #230, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/230.pdf, proof of Theorem 3, p.14 ('A ⪯ B ⟹ A^{⊗k} ⪯ B^{⊗k} when A, B ⪰ 0')

import Mathlib

namespace SublinearPauli.Fidelity

/-- Tensor powers preserve the Loewner order of positive semidefinite matrices (proof of
Theorem 3, p.14): if `0 ⪯ M₁ ⪯ M₂` then `M₁^{⊗N} ⪯ M₂^{⊗N}`, stated for the quadratic forms. -/
theorem loewner_tensor_power {α : Type} [Fintype α] (M₁ M₂ : Matrix α α ℝ)
    (h₁ : M₁.PosSemidef) (h₂ : (M₂ - M₁).PosSemidef) (N : ℕ) (v : (Fin N → α) → ℝ) :
    ∑ Q : Fin N → α, ∑ Q' : Fin N → α, v Q * v Q' * ∏ j, M₁ (Q j) (Q' j) ≤
      ∑ Q : Fin N → α, ∑ Q' : Fin N → α, v Q * v Q' * ∏ j, M₂ (Q j) (Q' j) := by sorry

end SublinearPauli.Fidelity
