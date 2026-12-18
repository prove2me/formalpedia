-- Prove2me | Theorems.hex_4b.hex_dc.Thm_RightEntanglement_proposition_15
-- name    : RightEntanglement.proposition_15
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:37:49.403606+00:00
-- url     : https://prove2.me/theorems/4bdcfd25-720e-5ed3-b57b-3cc84f3a9b1f
-- title:
--   Proposition 15 — Schmidt-form Magic-Square rigidity: canonical measurements $\otimes I_K$ and $D=I_4\otimes D_K$
-- statement:
--   Let $D>0$ act on a finite-dimensional Hilbert space $K_0$. Let $\{A^i_s\}_s$ and $\{B^j_t\}_t$, $i,j=1,2,3$, be POVMs on $K_0$ with outcomes indexed by the valid Magic-Square answers to $R_i$ and $C_j$. Suppose
--   $$A^i_sDB^j_t=0\quad\text{whenever } s_j\ne t_i.\qquad(40)$$
--   Then all six POVMs are projective. Moreover, there exist a Hilbert space $K$, a positive definite operator $D_K$ on $K$ and a unitary $U:K_0\cong\mathbb C^2\otimes\mathbb C^2\otimes K$ under which the six measurements are the joint-eigenbasis measurements of (3) tensored with $I_K$, and $D=I_4\otimes D_K$.
--
--   Differences from the source:
--   - encoding: finite-dimensional K₀, a Hilbert space K and a unitary K₀ ≅ ℂ² ⊗ ℂ² ⊗ K → K₀ = ℂ^ι, K = ℂ^k, and a matrix U : ℂ^ι → ℂ^{(Fin 2 × Fin 2) × Fin k} with U U† = 1 and U† U = 1; joint-eigenbasis effects as the spectral projections ∏_k (I + s_k M_{ik})/2; reason: K is finite-dimensional because K₀ is; same statement
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Proposition 15, p. 20

import Definitions.hex_b3.hex_c2.Def_RightEntanglement_Games
import Definitions.hex_89.hex_cf.Def_RightEntanglement_MagicSquare

open scoped ComplexOrder Matrix Kronecker

namespace RightEntanglement

/-- Proposition 15 (Schmidt-form Magic-Square rigidity), arXiv:2610.06512v1, p. 20. Let `D > 0`
act on the finite-dimensional Hilbert space `K₀ = ℂ^ι`, and let `{A^i_s}_s`, `{B^j_t}_t`,
`i, j = 1, 2, 3`, be POVMs on `K₀` with outcomes the valid Magic-Square answers to `R_i`, `C_j`.
Suppose `A^i_s D B^j_t = 0` whenever `s_j ≠ t_i` (40). Then all six POVMs are projective, and there
are a Hilbert space `K = ℂ^k`, a positive definite `D_K` on `K` and a unitary
`U : K₀ ≅ ℂ² ⊗ ℂ² ⊗ K` under which the six measurements are the joint-eigenbasis measurements of
(3) tensored with `I_K`, and `D = I_4 ⊗ D_K`. -/
theorem proposition_15 {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Matrix ι ι ℂ) (hD : D.PosDef)
    (A : (i : Fin 3) → RowAns i → Matrix ι ι ℂ) (B : (j : Fin 3) → ColAns j → Matrix ι ι ℂ)
    (hA : ∀ i, IsPOVM (A i)) (hB : ∀ j, IsPOVM (B j))
    (h40 : ∀ (i j : Fin 3) (s : RowAns i) (t : ColAns j), s.1 j ≠ t.1 i → A i s * D * B j t = 0) :
    (∀ i s, A i s * A i s = A i s) ∧ (∀ j t, B j t * B j t = B j t) ∧
      ∃ (k : ℕ) (U : Matrix (Q2 × Fin k) ι ℂ) (DK : Matrix (Fin k) (Fin k) ℂ),
        U * Uᴴ = 1 ∧ Uᴴ * U = 1 ∧ DK.PosDef ∧
        (∀ i s, U * A i s * Uᴴ = rowProj i s.1 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ∧
        (∀ j t, U * B j t * Uᴴ = colProj j t.1 ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) ∧
        U * D * Uᴴ = (1 : Matrix Q2 Q2 ℂ) ⊗ₖ DK := by sorry

end RightEntanglement
