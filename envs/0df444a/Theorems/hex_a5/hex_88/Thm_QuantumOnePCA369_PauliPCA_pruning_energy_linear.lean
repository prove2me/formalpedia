-- Prove2me | Theorems.hex_a5.hex_88.Thm_QuantumOnePCA369_PauliPCA_pruning_energy_linear
-- name    : QuantumOnePCA369.PauliPCA.pruning_energy_linear
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:05:24.25354+00:00
-- url     : https://prove2.me/theorems/a5884eaa-18bd-594d-96c6-e164f8acf830
-- title:
--   Pruning energy bound, linear in the noise (eq. (2) of Lemma 4.2)
-- statement:
--   Let $\sigma\in\mathbb C^{d\times d}$ be of the form
--
--   $$\sigma=\lambda|v\rangle\langle v|+\nu,$$
--
--   for a (possibly non-unit) vector $|v\rangle$, $\lambda>0$ and $\nu\succeq0$. Let $\hat\sigma=\sigma+\xi$ with $\xi$ Hermitian, let $k\ge1$, and let $\Pi$ be the orthogonal projection onto a top-$k$ eigenspace of $\hat\sigma$ (any choice in case of degeneracy). Then for every $t\ge\operatorname{tr}(\nu)$,
--
--   $$\big\|(I-\Pi)|v\rangle\big\|_2^2\;\le\;\frac{t}{\lambda k}+\frac{2\|\xi\|_\infty}{\lambda}.$$
--
--   This is the first energy bound, equation (2), in the proof of Lemma 4.2, with its explicit constants. The noise enters linearly in $\|\xi\|_\infty$. Lemma 4.2 itself trades this for a quadratic dependence on $\|\xi\|_\infty$ at the price of an unspecified constant. In the noise-free case $\xi=0$, the bound $\|(I-\Pi)v\|^2\le\operatorname{tr}(\nu)/(\lambda k)$ is the sharp per-layer pruning loss of Algorithm 4.
--
--   **Formalization Note** A top-$k$ projection (`IsTopKProj`) is an orthogonal projection of rank $k$ commuting with $\hat\sigma$ such that every unit vector in its range has Rayleigh quotient at least that of every unit vector in its kernel. $\|\xi\|_\infty$ is the $\ell^2$ operator norm `opNorm`.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Lemma 4.2 (p. 13), proof, equation (2): $\|(I-\Pi)|v\rangle\|_2^2\le\frac{\operatorname{tr}(\nu)}{\lambda k}+\frac{2\|\xi\|_\infty}{\lambda}$

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem pruning_energy_linear :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) (lam t : ℝ)
      (ν ξ Pj : Matrix ι ι ℂ) (k : ℕ),
      0 < lam → ν.PosSemidef → ξ.IsHermitian → 1 ≤ k →
      IsTopKProj ((lam : ℂ) • Matrix.vecMulVec v (star v) + ν + ξ) Pj k →
      (Matrix.trace ν).re ≤ t →
      normSq2 ((1 - Pj).mulVec v) ≤ t / (lam * k) + 2 * opNorm ξ / lam := by sorry

end QuantumOnePCA369.PauliPCA
