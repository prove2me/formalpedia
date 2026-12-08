-- Prove2me | Theorems.hex_b3.hex_44.Thm_EmbSelfTest_lemma_4_2
-- name    : EmbSelfTest.lemma_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:43:37.97526+00:00
-- url     : https://prove2.me/theorems/b344d7aa-703f-5e0f-95f8-e40bb68a9a29
-- title:
--   Lemma 4.2 — the corner PAP of the glued matrix-unit algebra is O_2
-- statement:
--   Let $H\neq\{0\}$, let $e_{ij},f_{ab}\in B(H)$ satisfy (4.1), $\mathcal A=C^*(e_{ij},f_{ab})$ and $P=e_{00}=f_{00}$. Then there is a unital $*$-isomorphism $\theta:\mathcal O_2\to P\mathcal AP$ with $V_r\mapsto f_{01}e_{r0}$ ($r=1,2$): a $*$-homomorphism $\theta:\mathcal O_2\to B(H)$ with $\theta(1)=P$ (the unit of $P\mathcal AP$), injective, with range exactly $P\mathcal AP$, and $\theta(V_r)=f_{01}e_{r0}$.
--
--   Differences from the source:
--   - encoding: Cuntz generators V_1, V_2 of O_2 (r ∈ {1, 2}) → generators V 0, V 1 (Fin 2) with θ(V k) = f_01 e_{k+1,0}; reason: Section 2.1 indexes the generators V_0, …, V_{d−1}; the shift k ↦ k + 1 matches the two conventions
--   - encoding: 'unital *-isomorphism θ : O_2 ↦ PAP' → non-unital *-homomorphism θ : O_2 → B(H) with θ(1) = P, injective, range θ = {P x P : x ∈ A}; reason: PAP is a C*-algebra with unit P, not a unital subalgebra of B(H); an injective *-homomorphism onto PAP sending 1 to P is a unital *-isomorphism onto PAP; the printed ↦ is →
--   - encoding: the Cuntz algebra O_2 → any (O, V) with ExactEmbezzlement.IsCuntzAlgebra O V (universal property for targets in the universe of O, the universe of H); reason: Mathlib has no universal C*-algebras; any two such presentations are isomorphic
-- source:
--   Connor Paddock, Simon Schmidt, A commuting operator self-test for exact entanglement embezzlement, arXiv:2609.38083v2, Lemma 4.2, p. 18

import Mathlib
import Definitions.hex_a8.hex_51.Def_EmbSelfTest_MatrixUnits

namespace EmbSelfTest

universe u

/-- Lemma 4.2 (arXiv:2609.38083v2, p. 18). Let `H ≠ {0}`, let `e_ij`, `f_ab ∈ B(H)` satisfy the
relations (4.1), `A = C*(e_ij, f_ab)` and `P = e_00 = f_00`. Then there is a unital
`*`-isomorphism `θ : O_2 → PAP` (unital: `θ(1) = P`, the unit of `PAP`) with
`V_r ↦ f_01 e_r0` (`r = 1, 2`; the generator `V k` of `O_2`, `k ∈ Fin 2`, plays `V_{k+1}`). -/
theorem lemma_4_2 {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] (e : Fin 3 → Fin 3 → (H →L[ℂ] H)) (f : Fin 2 → Fin 2 → (H →L[ℂ] H))
    (hef : IsGluedUnits e f) (O : Type u) [CStarAlgebra O] (V : Fin 2 → O)
    (hO : ExactEmbezzlement.IsCuntzAlgebra O V) :
    ∃ θ : O →⋆ₙₐ[ℂ] (H →L[ℂ] H), θ 1 = e 0 0 ∧ Function.Injective θ ∧
      Set.range θ = corner (e 0 0) (gluedAlg e f) ∧
      ∀ k : Fin 2, θ (V k) = f 0 1 * e k.succ 0 := by sorry

end EmbSelfTest
