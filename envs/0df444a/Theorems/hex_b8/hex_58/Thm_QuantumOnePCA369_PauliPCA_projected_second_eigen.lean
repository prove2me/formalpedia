-- Prove2me | Theorems.hex_b8.hex_58.Thm_QuantumOnePCA369_PauliPCA_projected_second_eigen
-- name    : QuantumOnePCA369.PauliPCA.projected_second_eigen
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:08:00.188025+00:00
-- url     : https://prove2.me/theorems/b85810aa-fd08-4c4b-a9fd-2e01c1294f18
-- title:
--   Rank-one interlacing: $\lambda_2(\Pi\sigma\Pi)\le\|\nu\|_\infty$ (proof of Lemma 4.1)
-- statement:
--   Let $\sigma=\lambda|\psi\rangle\langle\psi|+\nu$ with $\lambda\in\mathbb R$, a vector $|\psi\rangle$ and $\nu$ Hermitian. Let $\Pi$ be an orthogonal projection and let $|\phi\rangle$ be a top unit eigenvector of $\Pi\sigma\Pi$. Then every vector $|y\rangle$ orthogonal to $|\phi\rangle$ satisfies
--
--   $$\operatorname{Re}\langle y|\Pi\sigma\Pi|y\rangle\;\le\;\|\nu\|_\infty\,\big\||y\rangle\big\|_2^2 .$$
--
--   Equivalently, the second eigenvalue of the compression satisfies $\lambda_2(\Pi\sigma\Pi)\le\|\nu\|_\infty$. This is the rank-one interlacing step $\lambda_2(\Pi\sigma\Pi)\le\|\Pi\nu\Pi\|_\infty\le\|\nu\|_\infty$ in the proof of Lemma 4.1. Combined with $\lambda_1(\Pi\sigma\Pi)\ge\lambda\|\Pi|\psi\rangle\|^2$, it gives the spectral gap $\lambda_1(\Pi\sigma\Pi)-\lambda_2(\Pi\sigma\Pi)\ge\Delta-\lambda\|(I-\Pi)|\psi\rangle\|_2^2$ needed for the Davis–Kahan step.
--
--   **Formalization Note** The second eigenvalue is expressed through Rayleigh quotients on the orthogonal complement of the top eigenvector $|\phi\rangle$ (`IsTopEigvec`). $\|\nu\|_\infty$ is `opNorm ν`, the $\ell^2$ operator norm.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.1 (p. 13): "Next, by rank-1 interlacing, $\lambda_2(\Pi\sigma\Pi)\le\|\Pi\nu\Pi\|_\infty\le\|\nu\|_\infty$"

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

namespace QuantumOnePCA369.PauliPCA

theorem projected_second_eigen :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ φ : ι → ℂ) (lam : ℝ) (ν Pj : Matrix ι ι ℂ),
      ν.IsHermitian → IsOrthProj Pj →
      IsTopEigvec (Pj * ((lam : ℂ) • Matrix.vecMulVec ψ (star ψ) + ν) * Pj) φ →
      ∀ y : ι → ℂ, braket φ y = 0 →
        (braket y ((Pj * ((lam : ℂ) • Matrix.vecMulVec ψ (star ψ) + ν) * Pj).mulVec y)).re ≤
          opNorm ν * normSq2 y := by sorry

end QuantumOnePCA369.PauliPCA
