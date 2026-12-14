-- Prove2me | Theorems.hex_82.hex_78.Thm_WernerNondistill_lemma_4_1
-- name    : WernerNondistill.lemma_4_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T08:40:23.598393+00:00
-- url     : https://prove2.me/theorems/8278a63b-b5d6-51db-bdec-13b7b387e612
-- title:
--   Lemma 4.1 — symmetric rank-two projection bound $\|P_{aa}J_H(Z)\|^2\le\frac12\|Z\|_2^2$
-- statement:
--   Let $U,V$ be finite-dimensional, $H=U\otimes V$, and let $Z\in L(H)$ be complex symmetric ($Z^T=Z$, plain transpose) with $\mathrm{rank}Z\le2$. Then
--   $$\|P_{aa}J_H(Z)\|^2\le\tfrac12\|Z\|_2^2,$$
--   where $J_H(Z)=\sum_{a,b}Z_{ab}h_a\otimes h_b$ and $P_{aa}=\frac14(I-F_U)(I-F_V)$ on $H\otimes H$.
--
--   Differences from the source:
--   - encoding: J_H(Z) ∈ H ⊗ H and P_aa on H ⊗ H → the coefficient vector on (U×V)×(U×V) and the matrix ¼(I−F_U)(I−F_V); reason: same objects in the fixed basis
-- source:
--   Bharti, Gajjala, Haug, Two-copy nondistillability of Werner states: sharp partial-trace inequalities and finite-copy extensions, arXiv:2607.24479v1, Lemma 4.1, p. 7

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_c2.hex_fe.Def_WernerNondistill_DoubleSkew

/-!
Bharti, Gajjala, Haug, arXiv:2607.24479v1, Lemma 4.1, p. 7: "(Symmetric rank-two projection bound). Let `Z ∈ L(U ⊗ V)` satisfy
`Zᵀ = Z` and `rank Z ≤ 2`. Then `‖P_aa J_H(Z)‖² ≤ ½ ‖Z‖₂²` (34)."

`ᵀ` is the plain transpose (complex symmetric, not Hermitian).
-/

open Matrix

namespace WernerNondistill

/-- **Lemma 4.1.** If `Z ∈ L(U ⊗ V)` is complex symmetric (`Zᵀ = Z`, plain transpose) with
`rank Z ≤ 2`, then `‖P_aa J_H(Z)‖² ≤ ½ ‖Z‖₂²`. -/
theorem lemma_4_1 {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (Z : Matrix (U × V) (U × V) ℂ) (hZ : Zᵀ = Z) (hrank : Z.rank ≤ 2) :
    vecNormSq (Paa U V *ᵥ coeffVec Z) ≤ 1 / 2 * frobSq Z := by sorry

end WernerNondistill
