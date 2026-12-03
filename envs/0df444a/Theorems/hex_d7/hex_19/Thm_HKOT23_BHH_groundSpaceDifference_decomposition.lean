-- Prove2me | Theorems.hex_d7.hex_19.Thm_HKOT23_BHH_groundSpaceDifference_decomposition
-- name    : HKOT23.BHH.groundSpaceDifference_decomposition
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-02T21:58:53.053175+00:00
-- url     : https://prove2.me/theorems/d7190fb3-c60b-57d4-bad3-e5cc70cb76f4
-- title:
--   Orthogonal decomposition by differences of nested ground projections
-- statement:
--   Let $E$ be a complex Hilbert space and let $G_n:E\to E$ be self-adjoint continuous operators with $G_0=I$. Assume that whenever $i\le j$,
--   $$G_iG_j=G_jG_i=G_j.$$
--   For $N\in\mathbb N$ and $x\in\ker G_N$, define $D_i=G_i-G_{i+1}$. Then
--   $$x=\sum_{i=0}^{N-1}D_ix,\qquad \langle D_ix,D_jx\rangle=0\ (i\ne j),\qquad \|x\|^2=\sum_{i=0}^{N-1}\|D_ix\|^2.$$
--
--   This provides the orthogonal martingale decomposition for the local Hamiltonian gap argument.
-- source:
--   Local Lean source: `Solutions/HKOT23NachtergaeleDifferences.lean`, lines 41–70 (module `Solutions.HKOT23NachtergaeleDifferences`). Supporting formalization for the frame, overlap, and local-Hamiltonian arguments of BHH16 (https://arxiv.org/pdf/1208.0692v4), as used by HKOT23 Appendix C (https://arxiv.org/pdf/2302.14066v2).

import Definitions.hex_43.hex_85.Def_HKOT23Verified_HKOT23NachtergaeleDifferences
import Mathlib
import Theorems.hex_c1.hex_0f.Thm_HKOT23_BHH_groundSpaceDifference_mul_zero
set_option autoImplicit false
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem HKOT23.BHH.groundSpaceDifference_decomposition {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] (G : ℕ → E →L[ℂ] E)
    (hG : ∀ n,IsSelfAdjoint (G n)) (hzero : G 0=1)
    (hnest : ∀ i j,i ≤ j → G i*G j=G j ∧ G j*G i=G j)
    (N : ℕ) (x : E) (hx : G N x=0) :
    x=(∑ i : Fin N,HKOT23.BHH.groundSpaceDifference G i x) ∧
      (∀ i j : Fin N,i ≠ j → inner ℂ (HKOT23.BHH.groundSpaceDifference G i x)
        (HKOT23.BHH.groundSpaceDifference G j x)=0) ∧
      ‖x‖^2=(∑ i : Fin N,‖HKOT23.BHH.groundSpaceDifference G i x‖^2) := by sorry
