-- Prove2me | Theorems.hex_73.hex_e3.Thm_QuantumOnePCA369_PauliPCA_topk_eigenvector_isometry
-- name    : QuantumOnePCA369.PauliPCA.topk_eigenvector_isometry
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T14:29:33.027113+00:00
-- url     : https://prove2.me/theorems/73e3c9e1-0cd2-5428-809f-f74a7e3499b4
-- title:
--   Top-$k$ eigenvector isometry: $V^\dagger V=I$, $AV=V\Lambda_k$, $\mathrm{tr}(V^\dagger AV)=\sum_{j\le k}\lambda_j$
-- statement:
--   Let $A$ be an $N\times N$ complex Hermitian matrix with eigenvalues $\lambda_1(A)\ge\lambda_2(A)\ge\cdots\ge\lambda_N(A)$, and let $k\le N$. Then there is a matrix $V\in\mathbb C^{N\times k}$ whose columns $v_1,\dots,v_k$ are orthonormal eigenvectors of $A$ for the top $k$ eigenvalues. That is,
--
--   $$V^\dagger V=I_k,\qquad AV=V\,\mathrm{diag}\big(\lambda_1(A),\dots,\lambda_k(A)\big),\qquad \mathrm{tr}\big(V^\dagger AV\big)=\sum_{j=1}^k\lambda_j(A).$$
--
--   This is the matrix $V_s$ selected in line 11 of Algorithm 4 (Subspace Pruning). The paper's proofs use exactly these properties: orthonormal columns, so that $U_s=\tilde U_sV_s$ is again a partial isometry; and the invariance $AV=V\Lambda$, which makes $\Pi=VV^\dagger$ commute with $A$. The trace identity is the equality case of Ky Fan's maximum principle `ky_fan_trace_bound`. Together they show that the top-$k$ eigenvectors capture the largest possible energy $\mathrm{tr}(V^\dagger AV)$ among all $k$-dimensional isometries.
--
--   **Formalization Note** `eigenvalues₀` is indexed from $0$ in decreasing order, and `Fin.castLE hk j` reads the index $j<k$ as an index below $N$. The columns are taken from Mathlib's eigenvector basis `hA.eigenvectorBasis`, reindexed to match the sorted eigenvalues.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Algorithm 4, line 11 (p. 15): "Let $V_s$ be a matrix whose columns are top-$k$ eigenvectors of $\hat\rho_s$"; proof of Lemma 4.3 (p. 15): "By construction, the columns of $V_s$ are an orthonormal system spanning a top-$k$ eigenspace of the matrix $\hat\rho_s$"; spectral theorem for Hermitian matrices (Horn–Johnson, Matrix Analysis, 2nd ed., Theorem 4.1.5).

import Mathlib

open Matrix

namespace QuantumOnePCA369.PauliPCA

theorem topk_eigenvector_isometry :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) (k : ℕ) (hk : k ≤ Fintype.card n), ∃ V : Matrix n (Fin k) ℂ, Vᴴ * V = 1 ∧ A * V = V * Matrix.diagonal (fun j => ((hA.eigenvalues₀ (Fin.castLE hk j) : ℝ) : ℂ)) ∧ (Vᴴ * A * V).trace.re = ∑ j : Fin k, hA.eigenvalues₀ (Fin.castLE hk j) := by sorry

end QuantumOnePCA369.PauliPCA
