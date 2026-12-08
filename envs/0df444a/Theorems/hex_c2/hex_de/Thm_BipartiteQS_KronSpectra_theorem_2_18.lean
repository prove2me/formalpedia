-- Prove2me | Theorems.hex_c2.hex_de.Thm_BipartiteQS_KronSpectra_theorem_2_18
-- name    : BipartiteQS.KronSpectra.theorem_2_18
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T15:23:24.634086+00:00
-- url     : https://prove2.me/theorems/c2de7919-f30d-50ef-9ce5-408f76d16fd1
-- title:
--   Theorem 2.18 — if $g_{\mu\nu\lambda}\neq0$, some state on $\mathbb C^m\otimes\mathbb C^n$ has marginal and joint spectra $\bar\mu,\bar\nu,\bar\lambda$
-- statement:
--   Let $\mu$, $\nu$ and $\lambda$ be Young diagrams with $k\ge1$ boxes and at most $m$, $n$ and $mn$ rows, respectively. If the Kronecker coefficient $g_{\mu\nu\lambda}\neq0$, then there exists a density operator $\rho_{AB}$ on $\mathcal H_A\otimes\mathcal H_B=\mathbb C^m\otimes\mathbb C^n$ with
--   $$\operatorname{Spec}\rho_A=\bar\mu,\qquad\operatorname{Spec}\rho_B=\bar\nu,\qquad\operatorname{Spec}\rho_{AB}=\bar\lambda,$$
--   where $\rho_A=\operatorname{Tr}_B\rho_{AB}$, $\rho_B=\operatorname{Tr}_A\rho_{AB}$, spectra are in nonincreasing order and $\bar\lambda=\lambda/k$ is padded with zeros.
--
--   Differences from the source:
--   - encoding: µ, ν, λ diagrams with k boxes and at most m, n, mn rows → µ : Partition m k, ν : Partition n k, λ : Partition (m n) k with 0 < k; reason: the conclusion uses µ̄ = µ/k, which is undefined at k = 0 (at k = 0 every coefficient of the empty frames is 1 and no state has zero spectra), so the thesis's diagrams have k ≥ 1; same instances otherwise
--   - encoding: a density operator ρ_AB on ℂ^m ⊗ ℂ^n with Spec ρ_A = µ̄, Spec ρ_B = ν̄, Spec ρ_AB = λ̄ → a matrix ρ on Fin m × Fin n with IsSpectrumOf (Tr_B ρ) µ̄, IsSpectrumOf (Tr_A ρ) ν̄, IsSpectrumOf (ρ read on Fin (mn)) λ̄; reason: IsSpectrumOf says that the matrix is a density operator whose nonincreasingly ordered eigenvalues (zero-padded) are the given vector; same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Theorem 2.18, p. 52

import Mathlib
import Definitions.hex_61.hex_02.Def_BipartiteQS_KronSpectra_Basic

namespace BipartiteQS.KronSpectra

open QAlgorithms QAlgorithms.Schur KWSpectrum.Estimator

/-- Theorem 2.18, p. 52: let `µ ⊢ (k, m)`, `ν ⊢ (k, n)`, `λ ⊢ (k, mn)` be Young diagrams with
`k ≥ 1` boxes and at most `m`, `n`, `mn` rows. If `g_{µνλ} ≠ 0`, there is a density operator
`ρ_AB` on `ℂ^m ⊗ ℂ^n` (indexed by `Fin m × Fin n`) with `Spec ρ_A = µ̄` (2.35),
`Spec ρ_B = ν̄` (2.36) and `Spec ρ_AB = λ̄` (2.37), where `ρ_A = Tr_B ρ_AB`, `ρ_B = Tr_A ρ_AB`,
`ρ_AB` is read on `ℂ^{mn}` and `λ̄ = λ/k` (padded with zeros). (`IsSpectrumOf` already says that
the matrices are density operators.) -/
theorem theorem_2_18 {k m n : ℕ} (hk : 0 < k) (mu : Partition m k) (nu : Partition n k)
    (la : Partition (m * n) k) (hg : BipartiteQS.SpectraKron.kron mu nu la ≠ 0) :
    ∃ ρ : Matrix (Fin m × Fin n) (Fin m × Fin n) ℂ,
      IsSpectrumOf (traceRight ρ) (youngFrac mu) ∧
      IsSpectrumOf (traceLeft ρ) (youngFrac nu) ∧
      IsSpectrumOf (ρ.reindex finProdFinEquiv finProdFinEquiv) (youngFrac la) := by sorry

end BipartiteQS.KronSpectra
