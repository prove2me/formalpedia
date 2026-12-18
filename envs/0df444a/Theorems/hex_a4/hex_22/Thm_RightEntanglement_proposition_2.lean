-- Prove2me | Theorems.hex_a4.hex_22.Thm_RightEntanglement_proposition_2
-- name    : RightEntanglement.proposition_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:35:35.096004+00:00
-- url     : https://prove2.me/theorems/a422189b-c42c-5730-ad01-a8e11133827c
-- title:
--   Proposition 2 — exact Magic-Square rigidity on an arbitrary Hilbert space
-- statement:
--   Let $\{A^i_s\}_s$ and $\{B^j_t\}_t$, $i,j=1,2,3$, be POVMs on a complex Hilbert space $K_0$ of any dimension, with outcomes indexed by the valid Magic-Square answers to $R_i$ and $C_j$. Suppose
--   $$A^i_sB^j_t=0\quad\text{whenever } s_j\ne t_i.\qquad(16)$$
--   Then all six POVMs are projective, and there exist a Hilbert space $K$ and a unitary $U:K_0\cong\mathbb C^2\otimes\mathbb C^2\otimes K$ under which the six measurements are the joint-eigenbasis measurements of the square (3) tensored with $I_K$: $UA^i_sU^{-1}=\Pi^{\mathrm{row}\,i}_s\otimes I_K$ and $UB^j_tU^{-1}=\Pi^{\mathrm{col}\,j}_t\otimes I_K$.
--
--   Differences from the source:
--   - encoding: a Hilbert space K and a unitary identification K₀ ≅ ℂ² ⊗ ℂ² ⊗ K → a complete complex inner product space K in the universe of K₀ and a linear isometric equivalence K₀ ≃ ℓ²(Fin 2 × Fin 2; K), with M ⊗ I_K acting blockwise (`IntertwinesAmpl`); reason: ℂ² ⊗ ℂ² ⊗ K is ℓ² of four copies of K; same statement
--   - encoding: the six measurements are the joint-eigenbasis measurements of (3) → the effect for answer s (resp. t) is the spectral projection ∏_k (I + s_k M_{ik})/2 (resp. ∏_k (I + t_k M_{kj})/2); reason: these are the rank-one joint eigenprojections of the commuting row (column) observables with the answer's eigenvalues; no eigenvector phase is involved
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Proposition 2, p. 11

import Definitions.hex_8c.hex_a3.Def_RightEntanglement_HilbertOps
import Definitions.hex_89.hex_cf.Def_RightEntanglement_MagicSquare

namespace RightEntanglement

universe u

/-- Proposition 2 (Magic-Square rigidity), arXiv:2610.06512v1, p. 11. Let `{A^i_s}_s` and
`{B^j_t}_t`, `i, j = 1, 2, 3`, be POVMs on a complex Hilbert space `K₀` (any dimension), with
outcomes the valid Magic-Square answers to `R_i` and `C_j`. Suppose `A^i_s B^j_t = 0` whenever
`s_j ≠ t_i` (16). Then all six POVMs are projective, and there are a Hilbert space `K` and a unitary
`U : K₀ ≅ ℂ² ⊗ ℂ² ⊗ K` under which the six measurements are the joint-eigenbasis measurements of the
square (3) tensored with `I_K`: `U A^i_s U⁻¹ = Π^{row i}_s ⊗ I_K`, `U B^j_t U⁻¹ = Π^{col j}_t ⊗ I_K`. -/
theorem proposition_2 {K₀ : Type u} [NormedAddCommGroup K₀] [InnerProductSpace ℂ K₀]
    [CompleteSpace K₀] (A : (i : Fin 3) → RowAns i → (K₀ →L[ℂ] K₀))
    (B : (j : Fin 3) → ColAns j → (K₀ →L[ℂ] K₀)) (hA : ∀ i, IsPOVMOp (A i))
    (hB : ∀ j, IsPOVMOp (B j))
    (h16 : ∀ (i j : Fin 3) (s : RowAns i) (t : ColAns j), s.1 j ≠ t.1 i → A i s * B j t = 0) :
    (∀ i s, IsIdempotentElem (A i s)) ∧ (∀ j t, IsIdempotentElem (B j t)) ∧
      ∃ (K : Type u) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
        (U : K₀ ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Q2 => K)),
        (∀ i s, IntertwinesAmpl U (A i s) (rowProj i s.1)) ∧
        (∀ j t, IntertwinesAmpl U (B j t) (colProj j t.1)) := by sorry

end RightEntanglement
