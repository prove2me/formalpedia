-- Prove2me | Theorems.hex_d9.hex_1c.Thm_LeeYangTensors_lemma_13
-- name    : LeeYangTensors.lemma_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:47:43.267152+00:00
-- url     : https://prove2.me/theorems/d91c92e3-34ea-5efc-ba40-ca4e0bdb22b3
-- title:
--   Lemma 13: spectral gap of $H_s$ on the star graph equals $1-s^2$
-- statement:
--   Let $G$ be the star graph on $n\ge3$ vertices (vertex $1$ joined to each of $2,\dots,n$), so that $H_s=-\sum_{i=2}^n|\phi_s\rangle\langle\phi_s|_{1,i}$, and let $0\le s<1$. Let $\lambda_1\le\lambda_2\le\cdots$ be the eigenvalues of $H_s$ with multiplicity, and $\lambda^e_1$, $\lambda^o_1$ the smallest eigenvalues of $H_s$ restricted to the even-weight and odd-weight subspaces. Then
--
--   $$
--   \lambda_2-\lambda_1=\lambda^o_1-\lambda^e_1=1-s^2 .
--   $$
--
--   This shows that the lower bound $1-s^2$ of Conjecture 3 on the spectral gap of EPR-like Hamiltonians is attained.
--
--   **Formalization Note** Eigenvalues are the sorted real parts of the characteristic roots (with multiplicity); the even and odd sectors are the submatrices on even- and odd-weight bit strings, which are invariant subspaces of $H_s$.
--
--   Differences from the source:
--   - reading: s not restricted in Lemma 13 → 0 ≤ s < 1; reason: standing assumption of Section 5.4 (p. 20)
-- source:
--   Wong, Bravyi, Gosset, Liu, Lee-Yang tensors and Hamiltonian complexity, arXiv:2602.03605v1, Lemma 13, p. 23 (Eq. (71); proof pp. 23-24)

import Mathlib
import Definitions.hex_d7.hex_0b.Def_LeeYangTensors_Basic
import Definitions.hex_71.hex_02.Def_LeeYangTensors_Qubit
import Definitions.hex_1c.hex_bb.Def_LeeYangTensors_Hamiltonians

namespace LeeYangTensors

theorem lemma_13 {n : ℕ} (hn : 3 ≤ n) (s : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    eigAsc (eprLikeHam (starGraph n) s) 2 - eigAsc (eprLikeHam (starGraph n) s) 1 = 1 - s ^ 2 ∧
      eigAsc (oddSector (eprLikeHam (starGraph n) s)) 1
          - eigAsc (evenSector (eprLikeHam (starGraph n) s)) 1 = 1 - s ^ 2 := by sorry

end LeeYangTensors
