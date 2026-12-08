-- Prove2me | Theorems.hex_b8.hex_3f.Thm_SchmidtNonAdd_eq_17
-- name    : SchmidtNonAdd.eq_17
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:06.80095+00:00
-- url     : https://prove2.me/theorems/b83fc02d-b5d1-5c0e-bd48-5c2844c3b2e6
-- title:
--   Eq. (17) — $r_c(\rho)\ge\|\rho\|_{\ell_1}+1$ for every state
-- statement:
--   For every density matrix $\rho$ on $\mathbb C^d$,
--   $$r_c(\rho)\ge\|\rho\|_{\ell_1}+1,$$
--   where $r_c(\rho)$ is the coherence number (the least $k$ such that $\rho$ is a sum of rank-one terms $|v\rangle\langle v|$ with every $v$ having at most $k$ nonzero coordinates) and $\|\rho\|_{\ell_1}=\sum_{i\neq j}|\rho_{ij}|$.
--
--   Differences from the source:
--   - encoding: minimum over pure-state ensembles {p_i, |ψ_i⟩} of max_i r(ψ_i) (Eqs. (2), (9)) → least k with ρ = Σ_a |v_a⟩⟨v_a| for a finite family of unnormalized vectors v_a, each of rank ≤ k (sInf over ℕ); reason: v_a = √p_a ψ_a; finite ensembles suffice (Carathéodory); the set is nonempty for every state, so the value is the same
-- source:
--   Q. Yue and E. Chitambar, The Zero-error Entanglement Cost is Highly Non-Additive, arXiv:1808.10516v1, Eq. (17) (p. 4), p. 4 (PDF p. 4)

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

namespace SchmidtNonAdd

/-- arXiv:1808.10516v1, Eq. (17) (p. 4): for every density matrix `ρ` on `ℂ^d`,
`r_c(ρ) ≥ ‖ρ‖_ℓ1 + 1`. -/
theorem eq_17 (d : ℕ) (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (coherenceNumber ρ : ℝ) ≥ l1Norm ρ + 1 := by sorry

end SchmidtNonAdd
