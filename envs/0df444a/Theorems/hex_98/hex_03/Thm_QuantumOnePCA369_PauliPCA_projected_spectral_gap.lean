-- Prove2me | Theorems.hex_98.hex_03.Thm_QuantumOnePCA369_PauliPCA_projected_spectral_gap
-- name    : QuantumOnePCA369.PauliPCA.projected_spectral_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T18:15:08.043232+00:00
-- url     : https://prove2.me/theorems/9803d59e-fd6e-45a3-9f0f-27b321fca3e5
-- title:
--   Projected spectral gap: $\lambda_1(\Pi\sigma\Pi)-\lambda_2(\Pi\sigma\Pi)\ge\Delta-\lambda\|(I-\Pi)\psi\|^2$ (proof of Lemma 4.1)
-- statement:
--   This is the spectral-gap step in the proof of Lemma 4.1 (the projected Davis–Kahan bound).
--
--   Let $|\psi\rangle\in\mathbb C^d$ be a unit vector, $\lambda>0$, and $\nu\succeq0$ a positive semidefinite matrix, and put
--   $$\sigma=\lambda|\psi\rangle\langle\psi|+\nu .$$
--   Let $\Pi$ be an orthogonal projection ($\Pi^2=\Pi=\Pi^\dagger$) and let $\Delta$ be a real number with $\lambda-\|\nu\|_\infty\ge\Delta$. Write $\lambda_1(\Pi\sigma\Pi)\ge\lambda_2(\Pi\sigma\Pi)$ for the two largest eigenvalues of the Hermitian matrix $\Pi\sigma\Pi$, counted with multiplicity (with $\lambda_2:=0$ when $d=1$). Then
--   $$\lambda_1(\Pi\sigma\Pi)-\lambda_2(\Pi\sigma\Pi)\ \ge\ \Delta-\lambda\,\|(I-\Pi)|\psi\rangle\|_2^2 .$$
--
--   The inequality combines the two spectral facts used in the paper: the top eigenvalue satisfies $\lambda_1(\Pi\sigma\Pi)\ge\lambda\|\Pi|\psi\rangle\|_2^2$ (positivity of $\nu$), and by rank-one interlacing $\lambda_2(\Pi\sigma\Pi)\le\|\nu\|_\infty$. The resulting gap lower bound is what makes the Davis–Kahan step of Lemma 4.1 applicable to the perturbed matrix $\hat\sigma=\Pi\sigma\Pi+\xi$.
--
--   **Formalization Note** Eigenvalues are `sortedEig hA i`, the $i$-th largest eigenvalue (0-based) of the Hermitian matrix, with the Hermitian proof `hA` passed as an argument; $\|\nu\|_\infty$ is `opNorm ν`, $\|\cdot\|_2^2$ is `normSq2`. The paper's hypotheses $\langle\psi|\nu|\psi\rangle=0$ and $\Delta>0$ are not needed for this step and are omitted, which only strengthens the statement.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.1 (pp. 12–13): "By positivity of $\nu$, we note $\lambda_1(\Pi\sigma\Pi)\ge\lambda\|\Pi|\psi\rangle\|_2^2$ ... by rank-1 interlacing, $\lambda_2(\Pi\sigma\Pi)\le\|\Pi\nu\Pi\|_\infty\le\|\nu\|_\infty$. Hence, $\lambda_1(\Pi\sigma\Pi)-\lambda_2(\Pi\sigma\Pi)\ge\Delta-\lambda\|(I-\Pi)|\psi\rangle\|_2^2$."

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem projected_spectral_gap :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ) (lam Δ : ℝ) (ν Pj : Matrix ι ι ℂ)
      (hA : (Pj * ((lam : ℂ) • Matrix.vecMulVec ψ (star ψ) + ν) * Pj).IsHermitian),
      normSq2 ψ = 1 → 0 < lam → ν.PosSemidef → Δ ≤ lam - opNorm ν → IsOrthProj Pj →
      Δ - lam * normSq2 ((1 - Pj).mulVec ψ) ≤ sortedEig hA 0 - sortedEig hA 1 := by sorry

end QuantumOnePCA369.PauliPCA
