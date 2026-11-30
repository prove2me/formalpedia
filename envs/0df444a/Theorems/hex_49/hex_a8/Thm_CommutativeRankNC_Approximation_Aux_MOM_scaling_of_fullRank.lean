-- Prove2me | Theorems.hex_49.hex_a8.Thm_CommutativeRankNC_Approximation_Aux_MOM_scaling_of_fullRank
-- name    : CommutativeRankNC.Approximation.Aux.MOM_scaling_of_fullRank
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:19:07.948123+00:00
-- url     : https://prove2.me/theorems/49a83e33-9c79-4507-b3c5-44cbd8bfc31d
-- title:
--   Approximate operator scaling of tuples with a nonsingular element in their span
-- statement:
--   Let $D=(D_1,\dots,D_m)$ be a tuple of complex $n\times n$ matrices whose linear span contains an invertible matrix, i.e. $D(a)=\sum_i a_iD_i$ is invertible for some $a\in\mathbb C^m$. Then $D$ is approximately scalable: for every $\eta>0$ there are invertible $L,R\in GL_n(\mathbb C)$ such that the tuple $A_i=LD_iR$ satisfies
--   $$\operatorname{ds}(A)=\Bigl\|\sum_iA_iA_i^*-I_n\Bigr\|_F^2+\Bigl\|\sum_iA_i^*A_i-I_n\Bigr\|_F^2\le\eta .$$
--
--   This is the special case of Gurvits' scaling theorem (Theorem 3.2) that is used in the proof of Theorem 3.5, where the tuple is the restriction of the input pencil to a maximal nonsingular minor. A tuple whose span contains an invertible matrix is dimension non-decreasing, so the statement is an instance of the "if" direction of Theorem 3.2.
--
--   **Formalization Note** `Scalable D` quantifies over units of the matrix ring and uses the squared Frobenius distance `doublyStochasticDistance`; the case $n=0$ is included (the distance is then $0$).
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC (STOC 2027 #458), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/458.pdf, Theorem 3.2 (p.12) as used in the proof of Theorem 3.5 (pp.14–15); Gurvits 2004, Theorem 4.6; Appendix A Theorem A.2 (p.31)

import Definitions.hex_1a.hex_4c.Def_CommutativeRankNC_Approximation_Scaling

namespace CommutativeRankNC.Approximation

theorem Aux.MOM_scaling_of_fullRank {n m : ℕ} (D : Fin m → CMatrix n) (hD : HasFullRankSpan D) :
    Scalable D := by sorry

end CommutativeRankNC.Approximation
