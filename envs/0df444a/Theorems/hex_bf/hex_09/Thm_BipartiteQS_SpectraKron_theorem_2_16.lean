-- Prove2me | Theorems.hex_bf.hex_09.Thm_BipartiteQS_SpectraKron_theorem_2_16
-- name    : BipartiteQS.SpectraKron.theorem_2_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:26:15.549832+00:00
-- url     : https://prove2.me/theorems/bf09002a-b26e-50b3-9127-f8609a7681a2
-- title:
--   Theorem 2.16 — every $(\operatorname{Spec}\rho_{AB},\operatorname{Spec}\rho_A,\operatorname{Spec}\rho_B)$ is a limit of $(\bar\lambda_j,\bar\mu_j,\bar\nu_j)$ with $g_{\lambda_j\mu_j\nu_j}\ne0$
-- statement:
--   Let $\rho_{AB}$ be a density operator on $\mathbb C^m\otimes\mathbb C^n$ with marginals $\rho_A=\operatorname{Tr}_B\rho_{AB}$, $\rho_B=\operatorname{Tr}_A\rho_{AB}$, and let $\operatorname{Spec}\rho_{AB}\in\mathbb R^{mn}$, $\operatorname{Spec}\rho_A\in\mathbb R^m$, $\operatorname{Spec}\rho_B\in\mathbb R^n$ be their spectra in nonincreasing order. Then there is a sequence $(\lambda_j,\mu_j,\nu_j)_{j\in\mathbb N}$ of Young frames with $|\lambda_j|=|\mu_j|=|\nu_j|=k_j$, $\lambda_j$ with at most $mn$ rows, $\mu_j$ with at most $m$ rows and $\nu_j$ with at most $n$ rows, such that the Kronecker coefficient satisfies
--   $$g_{\lambda_j\mu_j\nu_j}\ne0\quad\text{for all }j,$$
--   and, with $\bar\lambda=\lambda/|\lambda|$ padded with zeros,
--   $$\lim_{j\to\infty}\bar\lambda_j=\operatorname{Spec}\rho_{AB},\qquad\lim_{j\to\infty}\bar\mu_j=\operatorname{Spec}\rho_A,\qquad\lim_{j\to\infty}\bar\nu_j=\operatorname{Spec}\rho_B.$$
--
--   Differences from the source:
--   - encoding: partitions λ_j, µ_j, ν_j with |λ_j| = |µ_j| = |ν_j|, λ̄_j → Spec ρ_AB ∈ ℝ^{mn}, µ̄_j → Spec ρ_A ∈ ℝ^m, ν̄_j → Spec ρ_B ∈ ℝ^n → frames λ_j ⊢ (k_j, mn), µ_j ⊢ (k_j, m), ν_j ⊢ (k_j, n) for a sequence k_j, normalised vectors zero-padded in ℝ^{mn}, ℝ^m, ℝ^n; reason: the limits are of vectors in ℝ^{mn}, ℝ^m, ℝ^n, so the frames are read with these row bounds (zero padding); the witnesses are existential, so bounding the heights can only make the Lean statement stronger
--   - encoding: g_{λ_j µ_j ν_j} ≠ 0 → kron µ_j ν_j λ_j ≠ 0 (multiplicity of V_{λ_j} in V_{µ_j} ⊗ V_{ν_j}); reason: the Kronecker coefficient is symmetric in its three indices (p. 37); the proof concludes g_{µνλ} ≠ 0 in this order
--   - encoding: for every density operator ρ_AB, with Spec the sorted spectrum → hypotheses IsSpectrumOf (ρ_AB read on Fin (mn)) r_AB, IsSpectrumOf (Tr_B ρ_AB) r_A, IsSpectrumOf (Tr_A ρ_AB) r_B; the conclusion is about r_AB, r_A, r_B; reason: every density operator has exactly one sorted spectrum, and the first hypothesis already says that ρ_AB is a density operator; same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 2.16, p. 48

import Mathlib
import Definitions.hex_51.hex_0e.Def_BipartiteQS_SpectraKron_Basic

namespace BipartiteQS.SpectraKron

open Filter Topology
open QAlgorithms QAlgorithms.Schur KWSpectrum.Estimator

/-- Theorem 2.16, p. 48: for every density operator `ρ_AB` on `ℂ^m ⊗ ℂ^n` (indexed by
`Fin m × Fin n`) with spectra `r_AB = Spec ρ_AB ∈ ℝ^{mn}` (the matrix read on `Fin (m n)`),
`r_A = Spec ρ_A`, `r_B = Spec ρ_B` (`ρ_A = Tr_B ρ_AB`, `ρ_B = Tr_A ρ_AB`), there is a sequence
`(λ_j, µ_j, ν_j)` of Young frames with `|λ_j| = |µ_j| = |ν_j| = k_j`, `λ_j ⊢ (k_j, mn)`,
`µ_j ⊢ (k_j, m)`, `ν_j ⊢ (k_j, n)`, such that `g_{µ_j ν_j λ_j} ≠ 0` for all `j` (2.24) and
`λ̄_j → Spec ρ_AB` (2.25), `µ̄_j → Spec ρ_A` (2.26), `ν̄_j → Spec ρ_B` (2.27) as `j → ∞`.
(`IsSpectrumOf` of the reindexed `ρ_AB` already says that `ρ_AB` is a density operator.) -/
theorem theorem_2_16 {m n : ℕ} (ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ)
    (rAB : Fin (m * n) → ℝ) (rA : Fin m → ℝ) (rB : Fin n → ℝ)
    (hAB : IsSpectrumOf (ρ.reindex finProdFinEquiv finProdFinEquiv) rAB)
    (hA : IsSpectrumOf (traceRight ρ) rA) (hB : IsSpectrumOf (traceLeft ρ) rB) :
    ∃ (k : ℕ → ℕ) (la : ∀ j, Partition (m * n) (k j)) (mu : ∀ j, Partition m (k j))
      (nu : ∀ j, Partition n (k j)),
      (∀ j, kron (mu j) (nu j) (la j) ≠ 0) ∧
      Tendsto (fun j => youngFrac (la j)) atTop (𝓝 rAB) ∧
      Tendsto (fun j => youngFrac (mu j)) atTop (𝓝 rA) ∧
      Tendsto (fun j => youngFrac (nu j)) atTop (𝓝 rB) := by sorry

end BipartiteQS.SpectraKron
