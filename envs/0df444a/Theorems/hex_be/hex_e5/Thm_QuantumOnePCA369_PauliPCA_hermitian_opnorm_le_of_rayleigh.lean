-- Prove2me | Theorems.hex_be.hex_e5.Thm_QuantumOnePCA369_PauliPCA_hermitian_opnorm_le_of_rayleigh
-- name    : QuantumOnePCA369.PauliPCA.hermitian_opnorm_le_of_rayleigh
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T18:18:45.079749+00:00
-- url     : https://prove2.me/theorems/bee5e90f-fab6-51b2-968f-5f2a75ac14e7
-- title:
--   $|\langle x|M|x\rangle|\le c\|x\|^2\ \forall x\Rightarrow\|M\|_\infty\le c$
-- statement:
--   Let $M$ be an $N\times N$ complex Hermitian matrix with $N\ge1$, and let $c\in\mathbb R$. If every quadratic form of $M$ is bounded in absolute value by $c$ times the squared norm,
--
--   $$|\langle x|M|x\rangle|\le c\,\|x\|^2\qquad\text{for all }x\in\mathbb C^N,$$
--
--   then
--
--   $$\|M\|_\infty\le c .$$
--
--   This is the converse of the Rayleigh–Ritz bound `hermitian_rayleigh_bounds`. Together they say that the operator norm of a Hermitian matrix is the best constant $c$ for its quadratic form. In the proof of Lemma 4.2 it turns the Loewner bound $(I-\Pi)\nu(I-\Pi)\preceq(I-\Pi)\hat\sigma(I-\Pi)-(I-\Pi)\xi(I-\Pi)$, a statement about quadratic forms, into the norm bound $\|(I-\Pi)\nu(I-\Pi)\|_\infty\le\mathrm{tr}(\nu)/k+2\|\xi\|_\infty$.
--
--   **Formalization Note** $\langle x|M|x\rangle$ is `star x ⬝ᵥ (M *ᵥ x)` and the hypothesis bounds its real part; for Hermitian $M$ this is the whole value. $\|x\|^2$ is `(star x ⬝ᵥ x).re`. The norm is the $L^2$ operator norm (`Matrix.Norms.L2Operator`). The proof uses the platform theorem `hermitian_opnorm_eq_max_abs_eigenvalue`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.2 (p. 14): "Note that $(I-\Pi)\nu(I-\Pi)\preceq(I-\Pi)\hat\sigma(I-\Pi)-(I-\Pi)\xi(I-\Pi)$. And hence, $\|(I-\Pi)\nu\|_\infty^2\le\mathrm{tr}(\nu)\cdot\|(I-\Pi)\nu(I-\Pi)\|_\infty\le\frac{\mathrm{tr}(\nu)^2}{k}+2\,\mathrm{tr}(\nu)\|\xi\|_\infty$", where a bound on quadratic forms is turned into an operator-norm bound; the variational characterization of the spectral norm of a Hermitian matrix (Horn–Johnson, Matrix Analysis, 2nd ed., Theorem 4.2.2).

import Mathlib

open Matrix
open scoped Matrix.Norms.L2Operator

namespace QuantumOnePCA369.PauliPCA

theorem hermitian_opnorm_le_of_rayleigh :
    ∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (M : Matrix n n ℂ), M.IsHermitian → ∀ c : ℝ, (∀ x : n → ℂ, |(star x ⬝ᵥ (M *ᵥ x)).re| ≤ c * (star x ⬝ᵥ x).re) → ‖M‖ ≤ c := by sorry

end QuantumOnePCA369.PauliPCA
