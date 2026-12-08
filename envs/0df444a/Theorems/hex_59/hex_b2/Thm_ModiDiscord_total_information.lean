-- Prove2me | Theorems.hex_59.hex_b2.Thm_ModiDiscord_total_information
-- name    : ModiDiscord.total_information
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:39:27.189597+00:00
-- url     : https://prove2.me/theorems/59b29407-945e-5eac-af56-eec08ee7efae
-- title:
--   Sec. III.C.1, Eq. (58) — total information $\sum_jS(A_j)-S(A_1\dots A_N)=S(\rho\|\pi_\rho)$
-- statement:
--   For every number $N$ of parties and every $N$-partite finite-dimensional state $\rho$, $T(A_1\dots A_N)=\sum_{j=1}^NS(A_j)-S(A_1\dots A_N)$ equals the relative entropy $S(\rho\|\pi_\rho)$ to the product $\pi_\rho=\rho_{A_1}\otimes\cdots\otimes\rho_{A_N}$ of the marginals.
--
--   Differences from the source:
--   - encoding: S(ρ‖π_ρ) a real number → the published qRelEntropy in EReal (+∞ off support), compared with the real total information cast to EReal; reason: supp ρ ⊆ supp π_ρ, so the value is finite; same instances
--   - encoding: N parties A_1 … A_N → N : ℕ arbitrary, parties indexed by Fin N; reason: N = 0 (the one-point system) is included and both sides are 0 there; every N ≥ 1 is the source's case
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. III.C.1, Eq. (58), p. 18

import Definitions.hex_8f.hex_9b.Def_ModiDiscord_Multipartite

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Total information, Eq. (58)** (Modi et al., arXiv:1112.6238v3, Sec. III.C.1, p. 18). For every
`N`-partite finite-dimensional state `ρ`, `T(A_1 … A_N) = Σ_j S(A_j) − S(A_1 … A_N)` equals the
relative entropy `S(ρ ‖ π_ρ)` to the product `π_ρ = ρ_{A_1} ⊗ ⋯ ⊗ ρ_{A_N}` of its marginals. -/
theorem total_information {N : ℕ} {X : Fin N → Type} [∀ j, Fintype (X j)]
    [∀ j, DecidableEq (X j)] (ρ : Matrix ((j : Fin N) → X j) ((j : Fin N) → X j) ℂ)
    (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (((∑ j, QAlgorithms.vnEntropy (marginal ρ j)) - QAlgorithms.vnEntropy ρ : ℝ) : EReal) =
      WildeQIT.QMemory.qRelEntropy ρ (prodMarginals ρ) := by sorry

end ModiDiscord
