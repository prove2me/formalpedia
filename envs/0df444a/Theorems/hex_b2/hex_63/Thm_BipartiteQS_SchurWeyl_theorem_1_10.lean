-- Prove2me | Theorems.hex_b2.hex_63.Thm_BipartiteQS_SchurWeyl_theorem_1_10
-- name    : BipartiteQS.SchurWeyl.theorem_1_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:04:08.354132+00:00
-- url     : https://prove2.me/theorems/b26308ac-6cd5-547c-9f5d-6c6961734456
-- title:
--   Theorem 1.10 (Schur–Weyl duality) — $(\mathbb C^d)^{\otimes k}\cong\bigoplus_{\lambda\vdash(k,d)}U_\lambda\otimes V_\lambda$ with irreducible $U_\lambda$, $V_\lambda$
-- statement:
--   Let $\mathcal H=(\mathbb C^d)^{\otimes k}$. Let $V(\pi)$ be the natural representation (1.4) of the symmetric group $S_k$ on $\mathcal H$, and $U(x)=x^{\otimes k}$ the tensor representation (1.5) of $U(d)$. Then there are:
--
--   - for every Young frame $\lambda\vdash(k,d)$ (part ii), an irreducible representation $U_\lambda$ of $U(d)$ and an irreducible representation $V_\lambda$ of $S_k$, where $V_\lambda$ is the irreducible representation labelled by $\lambda$, i.e. associated with the Young symmetriser $e_T$ of every standard tableau $T$ of frame $\lambda$ (Theorem 1.14);
--   - an isomorphism $\mathcal H\cong\bigoplus_\lambda U_\lambda\otimes V_\lambda$ (1.7).
--
--   Under this isomorphism, for all $x\in U(d)$ and $\pi\in S_k$,
--   $$U(x)=\bigoplus_\lambda U_\lambda(x)\otimes 1_{V_\lambda}\quad(1.8),\qquad V(\pi)=\bigoplus_\lambda 1_{U_\lambda}\otimes V_\lambda(\pi)\quad(1.9).$$
--
--   Differences from the source:
--   - reading: V_λ labelled by the frame λ (the label is the one of §1.2) → V_λ(e_T) ≠ 0 for every standard tableau T of frame λ; reason: §1.2 (pp. 10–13) defines V_λ as the irreducible representation of the minimal projection (f^λ/k!) e_T; without the label the statement would only count summands. U_λ is the representation paired with V_λ (p. 9), so it is existential, as in the proof
--   - encoding: isomorphism (1.7) and the identities (1.8), (1.9) → mutually inverse matrices S, S⁻¹ between words and ⊕_λ Fin m_λ × Fin n_λ, with S U(x) S⁻¹ and S V(π) S⁻¹ block diagonal; U_λ, V_λ on ℂ^{m_λ}, ℂ^{n_λ}; reason: choice of bases; same instances
--   - encoding: Young frames λ ⊢ (k, d) → nonincreasing (λ_1, …, λ_d) ∈ ℕ^d with ∑ λ_i = k; reason: the thesis’s own definition (p. 10)
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 1.10, p. 9

import Mathlib
import Definitions.hex_5c.hex_b4.Def_BipartiteQS_SchurWeyl_GroupAlgebra
import Definitions.hex_63.hex_78.Def_BipartiteQS_SchurWeyl_TensorActions
import Definitions.hex_61.hex_97.Def_BipartiteQS_SchurWeyl_Young

set_option autoImplicit false

namespace BipartiteQS.SchurWeyl

open Matrix
open scoped Kronecker

/-- **Theorem 1.10** (Schur–Weyl duality; Christandl, arXiv:quant-ph/0604183v1, p. 9). Let
`H = (ℂ^d)^{⊗k}`, `V(π)` the natural representation (1.4) of `S_k` on `H` and `U(x) = x^{⊗k}` the
tensor representation (1.5) of `U(d)`. Then, with the sums over the Young frames `λ ⊢ (k, d)`
(part ii), there are irreducible representations `U_λ` of `U(d)` and `V_λ` of `S_k`, where `V_λ`
is the irreducible representation of `S_k` labelled by `λ` (associated with the Young symmetriser
`e_T` of every standard tableau `T` of frame `λ`, Theorem 1.14), and an isomorphism
`H ≅ ⊕_λ U_λ ⊗ V_λ` (1.7) under which `U(x) = ⊕_λ U_λ(x) ⊗ 1_{V_λ}` (1.8) and
`V(π) = ⊕_λ 1_{U_λ} ⊗ V_λ(π)` (1.9). -/
theorem theorem_1_10 (d k : ℕ) :
    ∃ (m n : Frame k d → ℕ)
      (U : ∀ fr : Frame k d, Representation ℂ (Matrix.unitaryGroup (Fin d) ℂ) (Fin (m fr) → ℂ))
      (V : ∀ fr : Frame k d, Representation ℂ (Equiv.Perm (Fin k)) (Fin (n fr) → ℂ))
      (S : Matrix (Σ fr : Frame k d, Fin (m fr) × Fin (n fr)) (Word d k) ℂ)
      (Sinv : Matrix (Word d k) (Σ fr : Frame k d, Fin (m fr) × Fin (n fr)) ℂ),
      -- (1.7): `S : H → ⊕_λ U_λ ⊗ V_λ` is a linear isomorphism
      S * Sinv = 1 ∧ Sinv * S = 1 ∧
      -- (1.8)
      (∀ x : Matrix.unitaryGroup (Fin d) ℂ,
        S * tensorPow k (x : Matrix (Fin d) (Fin d) ℂ) * Sinv =
          Matrix.blockDiagonal' fun fr =>
            LinearMap.toMatrix' (U fr x) ⊗ₖ (1 : Matrix (Fin (n fr)) (Fin (n fr)) ℂ)) ∧
      -- (1.9)
      (∀ π : Equiv.Perm (Fin k),
        S * permOp d k π * Sinv =
          Matrix.blockDiagonal' fun fr =>
            (1 : Matrix (Fin (m fr)) (Fin (m fr)) ℂ) ⊗ₖ LinearMap.toMatrix' (V fr π)) ∧
      -- `U_λ` and `V_λ` are irreducible
      (∀ fr : Frame k d, (U fr).IsIrreducible ∧ (V fr).IsIrreducible) ∧
      -- `V_λ` is the irreducible representation of `S_k` labelled by `λ`
      (∀ (fr : Frame k d) (T : StdTableau fr), AssociatedWith (V fr) (youngSym T.1)) := by sorry

end BipartiteQS.SchurWeyl
