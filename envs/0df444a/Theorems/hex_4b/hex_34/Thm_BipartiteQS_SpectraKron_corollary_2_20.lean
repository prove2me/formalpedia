-- Prove2me | Theorems.hex_4b.hex_34.Thm_BipartiteQS_SpectraKron_corollary_2_20
-- name    : BipartiteQS.SpectraKron.corollary_2_20
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:26:35.852485+00:00
-- url     : https://prove2.me/theorems/4b34d8e8-fa05-5155-8364-c9254ca6adc1
-- title:
--   Corollary 2.20 (Triangle Inequality) — $S(\rho_{AB})\ge|S(\rho_A)-S(\rho_B)|$
-- statement:
--   The von Neumann entropy $S(\rho)=-\operatorname{Tr}\rho\log\rho$ (logarithm to base 2) obeys the triangle inequality: for every density operator $\rho_{AB}$ on a finite-dimensional $\mathcal H_A\otimes\mathcal H_B$, with $\rho_A=\operatorname{Tr}_B\rho_{AB}$ and $\rho_B=\operatorname{Tr}_A\rho_{AB}$,
--   $$S(\rho_{AB})\ge|S(\rho_A)-S(\rho_B)|.$$
--
--   Differences from the source:
--   - encoding: ρ_AB on H_A ⊗ H_B (finite-dimensional) → density matrix on ℂ^{ι × κ} for finite types ι, κ; reason: every finite-dimensional H_A ⊗ H_B is ℂ^ι ⊗ ℂ^κ; same instances
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Corollary 2.20, p. 55

import Mathlib
import Definitions.hex_51.hex_0e.Def_BipartiteQS_SpectraKron_Basic

namespace BipartiteQS.SpectraKron

open QAlgorithms

/-- Corollary 2.20 (Triangle Inequality), p. 55: the von Neumann entropy (base 2) obeys the
triangle inequality: for every density operator `ρ_AB` on `H_A ⊗ H_B` (finite-dimensional),
`S(ρ_AB) ≥ |S(ρ_A) − S(ρ_B)|`, where `ρ_A = Tr_B ρ_AB` and `ρ_B = Tr_A ρ_AB`. -/
theorem corollary_2_20 {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (ρ : Matrix (ι × κ) (ι × κ) ℂ) (hρ : IsDensityMatrix ρ) :
    |vnEntropy (traceRight ρ) - vnEntropy (traceLeft ρ)| ≤ vnEntropy ρ := by sorry

end BipartiteQS.SpectraKron
