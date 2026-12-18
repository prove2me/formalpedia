-- Prove2me | Theorems.hex_7b.hex_78.Thm_ExactEmbezzlement_theorem_3_5
-- name    : ExactEmbezzlement.theorem_3_5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:05.81389+00:00
-- url     : https://prove2.me/theorems/7b786ef3-1970-53e5-bed0-deed6e6d894c
-- title:
--   Theorem 3.5 — self-testing of bipartite exact embezzlement (corrected: index $i$ in clause (2))
-- statement:
--   For $a=1,2$ let $(R_a,T_a,\psi_a)$ be a bipartite exact embezzlement protocol for the same $\varphi$ in $(M_a,M_a',H_a)$. Let $N_a=W^*(\{R_{a,i0}:i=0,\dots,d-1\})\subseteq M_a$, let $P_a$ (resp. $P_a'$) be the support projection of the marginal of $\psi_a$ on $N_a$ (resp. on the commutant $N_a'$), $Q_a=P_aP_a'$, and
--   $$V_{a,i}=Q_aR_{a,i0}^*Q_a,\qquad W_{a,j}=Q_aT_{a,j0}^*Q_a\qquad(0\le i,j\le d-1),$$
--   operators on $Q_aH_a$. Then there is a unitary $U:Q_1H_1\to Q_2H_2$ with
--
--   1. $U\psi_1=\psi_2$;
--   2. $UV_{1,i}U^*=V_{2,i}$ and $UW_{1,j}U^*=W_{2,j}$ for all $i,j$;
--   3. $U(Q_1N_1Q_1)U^*=Q_2N_2Q_2$ and $U(Q_1N_1'Q_1)U^*=Q_2N_2'Q_2$.
--
--   Exact embezzlement of $\varphi$ thus determines the catalyst, both parties' compressed operators and the compressed algebras up to one unitary: it is a self-test.
--
--   Differences from the source:
--   - correction: clause (2) "UV_{1,j}U^* = V_{2,j} and UW_{1,j}U^* = W_{2,j} for all i, j" → ∀ i, U V_{1,i} U^* = V_{2,i} and ∀ j, U W_{1,j} U^* = W_{2,j}; reason: index typo: i is quantified but unused in the printed clause (also in the p. 2 restatement); Theorem 3.6 on the same page states UV_{1,i}U^* = V_{2,i} for all i, and V_{a,i} is defined for every i
--   - encoding: the vector ψ regarded as an element of the compressed space → the orthogonal projection of ψ onto that subspace (`toSub`); reason: the support projections fix ψ (p. 8), so this is ψ itself
--   - encoding: Q_a = P_aP_a′ and Q_aH_a → the closed subspace P_aH_a ∩ P_a′H_a (`qSubspace` of N_a); reason: P_a ∈ N_a and P_a′ ∈ N_a′ commute, so P_aP_a′ projects onto P_aH_a ∩ P_a′H_a
--   - encoding: U(Q_1N_1Q_1)U^* = Q_2N_2Q_2 (algebras on Q_aH_a) → equality of the sets {U(Q_1XQ_1)U^* : X ∈ N_1} and {Q_2YQ_2 : Y ∈ N_2} of operators on Q_2H_2 (same for N_a′); reason: compressions regarded as operators on Q_aH_a
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Theorem 3.5, p. 21 (PDF page 21)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- **Theorem 3.5** (arXiv:2605.22713v2, p. 21): self-testing of bipartite exact embezzlement.
For `a = 1, 2` let `(R_a, T_a, ψ_a)` exactly embezzle `φ` in `(M_a, M_a', H_a)`,
`N_a = W^*({R_{a,i0}})`, `P_a` (resp. `P_a'`) the support projection of the marginal of `ψ_a` on
`N_a` (resp. on `N_a'`), `Q_a = P_a P_a'` (range `Q_a H_a = qSubspace N_a ψ_a`), and
`V_{a,i} = Q_a R_{a,i0}^* Q_a`, `W_{a,j} = Q_a T_{a,j0}^* Q_a` on `Q_a H_a`. Then a unitary
`U : Q_1 H_1 → Q_2 H_2` satisfies (1) `Uψ_1 = ψ_2`, (2) `U V_{1,i} U^* = V_{2,i}` and
`U W_{1,j} U^* = W_{2,j}` for all `i, j`, (3) `U(Q_1 N_1 Q_1)U^* = Q_2 N_2 Q_2` and
`U(Q_1 N_1' Q_1)U^* = Q_2 N_2' Q_2`. -/
theorem theorem_3_5 {d : ℕ} (φ : SchmidtState d) {H₁ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] {H₂ : Type*} [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (M₁ : VonNeumannAlgebra H₁) (R₁ T₁ : BlockMat d H₁) (ψ₁ : H₁)
    (M₂ : VonNeumannAlgebra H₂) (R₂ T₂ : BlockMat d H₂) (ψ₂ : H₂)
    (h₁ : IsBipartite M₁ φ R₁ T₁ ψ₁) (h₂ : IsBipartite M₂ φ R₂ T₂ ψ₂) :
    ∃ U : qSubspace (colAlg φ R₁) ψ₁ ≃ₗᵢ[ℂ] qSubspace (colAlg φ R₂) ψ₂,
      U (toSub (qSubspace (colAlg φ R₁) ψ₁) ψ₁) = toSub (qSubspace (colAlg φ R₂) ψ₂) ψ₂ ∧
      (∀ i, conjBy U (compress (qSubspace (colAlg φ R₁) ψ₁) (star (R₁ i φ.zero))) =
        compress (qSubspace (colAlg φ R₂) ψ₂) (star (R₂ i φ.zero))) ∧
      (∀ j, conjBy U (compress (qSubspace (colAlg φ R₁) ψ₁) (star (T₁ j φ.zero))) =
        compress (qSubspace (colAlg φ R₂) ψ₂) (star (T₂ j φ.zero))) ∧
      conjBy U '' compressSet (qSubspace (colAlg φ R₁) ψ₁) (colAlg φ R₁) =
        compressSet (qSubspace (colAlg φ R₂) ψ₂) (colAlg φ R₂) ∧
      conjBy U '' compressSet (qSubspace (colAlg φ R₁) ψ₁) (colAlg φ R₁).commutant =
        compressSet (qSubspace (colAlg φ R₂) ψ₂) (colAlg φ R₂).commutant := by sorry

end ExactEmbezzlement
