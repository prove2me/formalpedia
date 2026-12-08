-- Prove2me | Theorems.hex_8e.hex_f2.Thm_SutterCapApprox_proposition_2_10
-- name    : SutterCapApprox.proposition_2_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:49.367743+00:00
-- url     : https://prove2.me/theorems/8ef2f745-ee4d-5e5e-b2b9-d4db4ba9bb8f
-- title:
--   Proposition 2.10: projection onto the Frobenius ball, $\pi_\Lambda(B)=U\operatorname{diag}(\pi_\Lambda(\varsigma(B)))V^\top$
-- statement:
--   Let $r\ge0$ and $\Lambda=\{A\in H^M:\|\varsigma(A)\|_2\le r\}$, $\varsigma(A)$ the vector of singular values. Every $B\in H^M$ has a unique projection onto $\Lambda$ in the Frobenius norm, given by $\pi_\Lambda(B)=U\operatorname{diag}(\pi_\Lambda(\varsigma(B)))V^\top$, where $B=U\operatorname{diag}(\varsigma(B))V^\top$ is the singular value decomposition of $B$ and $\pi_\Lambda(x)=rx/\|x\|_2$ if $\|x\|_2>r$, $\pi_\Lambda(x)=x$ otherwise.
--
--   Differences from the source:
--   - encoding: ‖ς(A)‖₂ ≤ r → ‖A‖_F ≤ r; reason: ‖ς(A)‖₂ = ‖A‖_F
--   - encoding: the singular value decomposition B = U diag(ς(B)) V^⊤ → every factorization B = U diag(sv) V^⊤ with U, V^⊤ unitary and sv ≥ 0; reason: these are exactly the SVDs of B, with the singular values in any order; π_Λ(x) is order-equivariant
--   - encoding: 'the unique projection … is given by' → a unique Frobenius-nearest point exists in Λ, and U diag(π_Λ(sv)) V^⊤ lies in Λ and is nearest; reason: definition of the projection
--   - encoding: dim H = M → hypothesis 1 ≤ M; reason: the paper's Hilbert space is nonzero
-- source:
--   D. Sutter, T. Sutter, P. Mohajerin Esfahani and R. Renner, Efficient Approximation of Quantum Channel Capacities, arXiv:1407.8202v1, Proposition 2.10, pp. 6-7

import Definitions.hex_2d.hex_da.Def_SuperaddPerm_QuantumBasics
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy
import Definitions.hex_99.hex_7b.Def_SutterCapApprox_Basic
import Definitions.hex_90.hex_16.Def_SutterCapApprox_Discrete
import Definitions.hex_8c.hex_9b.Def_SutterCapApprox_Algorithms
open Matrix
open ShadowTomography.QuantumLB (vnEntropy)

set_option autoImplicit false

namespace SutterCapApprox

/-- Proposition 2.10 (Projection on Frobenius norm ball), arXiv:1407.8202v1, pp. 6-7. Let
`Λ = {A ∈ H^M : ‖ς(A)‖₂ ≤ r}`, `r ≥ 0`. Every `B ∈ H^M` has a unique Frobenius-nearest point in
`Λ`, and for a singular value decomposition `B = U diag(ς(B)) V^⊤` it is
`π_Λ(B) = U diag(π_Λ(ς(B))) V^⊤`, with `π_Λ(x) = r x/‖x‖₂` if `‖x‖₂ > r` and `x` otherwise. -/
theorem proposition_2_10 {M : ℕ} (hM : 1 ≤ M) (r : ℝ) (hr : 0 ≤ r)
    (B : Matrix (Fin M) (Fin M) ℂ) (hB : B.IsHermitian) :
    (∃! A : Matrix (Fin M) (Fin M) ℂ, A ∈ LamBall M r ∧
      ∀ A' ∈ LamBall M r, frobNorm (B - A) ≤ frobNorm (B - A')) ∧
    ∀ (U V : Matrix (Fin M) (Fin M) ℂ) (sv : Fin M → ℝ),
      U ∈ Matrix.unitaryGroup (Fin M) ℂ → Vᵀ ∈ Matrix.unitaryGroup (Fin M) ℂ →
      (∀ i, 0 ≤ sv i) → B = U * Matrix.diagonal (fun i => (sv i : ℂ)) * Vᵀ →
      U * Matrix.diagonal (fun i => (projVec r sv i : ℂ)) * Vᵀ ∈ LamBall M r ∧
        ∀ A' ∈ LamBall M r,
          frobNorm (B - U * Matrix.diagonal (fun i => (projVec r sv i : ℂ)) * Vᵀ) ≤
            frobNorm (B - A') := by sorry

end SutterCapApprox
