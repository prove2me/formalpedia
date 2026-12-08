-- Prove2me | Theorems.hex_86.hex_c1.Thm_BrandaoWitnessEnt_eq_34
-- name    : BrandaoWitnessEnt.eq_34
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:53:04.73488+00:00
-- url     : https://prove2.me/theorems/86c1b6cd-dc02-5648-928d-4b98c975aa11
-- title:
--   Eq. (34) (corrected: lower bound, not equality) — $R^{PPT}_G(\rho)\ge N(\rho)/\lambda_{\max}(P^{T_A})$
-- statement:
--   Let $\rho$ be a density operator on $\mathbb C^a\otimes\mathbb C^b$ whose partial transpose $\rho^{T_A}$ is not positive semidefinite. Let $P$ be the projector onto the negative eigenspace of $\rho^{T_A}$. Then
--   $$R^{PPT}_G(\rho)=E^{PPT}_{\infty:1}(\rho)\ \ge\ \frac{N(\rho)}{\lambda_{\max}(P^{T_A})}.$$
--   The paper prints equality, which fails for generic states.
--
--   Differences from the source:
--   - correction: R^{PPT}_G(ρ) = N(ρ)/λ_max(P^{T_A}) → R^{PPT}_G(ρ) ≥ N(ρ)/λ_max(P^{T_A}); reason: Q = P/λ_max(P^{T_A}) gives the feasible decomposable witness Q^{T_A} ⪯ I with −Tr(Q^{T_A}ρ) = N(ρ)/λ_max(P^{T_A}), which proves ≥. Equality fails: planning SDPs found 22 of 40 random two-qubit states with strict inequality (one instance 0.4402 vs 0.4090) and most 3 × 3 states (0.7579 vs 0.4027). Excluded: the equality claim; no state is excluded from the inequality
--   - reading: P, the projector onto the negative eigenspace of ρ^{T_A} → hypothesis that ρ^{T_A} is not positive semidefinite; reason: for a PPT state P = 0 and the quotient is undefined; the formula concerns NPT states
-- source:
--   Brandão, Quantifying Entanglement with Witness Operators, arXiv:quant-ph/0503152v10, Eq. (34), p. 7

import Mathlib
import Definitions.hex_82.hex_85.Def_BrandaoWitnessEnt_Bipartite

open Matrix
open scoped ComplexOrder Kronecker

namespace BrandaoWitnessEnt

/-- **Eq. (34)** (p. 7), corrected. For every density operator `ρ` on `ℂ^a ⊗ ℂ^b` with `ρ^{T_A}`
not positive semidefinite, with `P` the projector onto the negative eigenspace of `ρ^{T_A}`:
`R^{PPT}_G(ρ) ≥ N(ρ)/λ_max(P^{T_A})`. The paper prints equality, which fails for generic states. -/
theorem eq_34 {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : IsDensity ρ)
    (hNPT : ¬ (LyuNegativity.ptA ρ).PosSemidef) :
    bipNegativity ρ / lambdaMax (LyuNegativity.ptA (negProj ρ)) ≤ bipEPPTinf1 ρ := by sorry

end BrandaoWitnessEnt
