-- Prove2me | Theorems.hex_4e.hex_b8.Thm_OneHalfDeFinetti_lemma_IV_2
-- name    : OneHalfDeFinetti.lemma_IV_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:37.125113+00:00
-- url     : https://prove2.me/theorems/4eb884fb-537b-5f54-9f1e-447f67d7e826
-- title:
--   Lemma IV.2 (corrected: $\le$): $\rho^k_\lambda$ is at least as close to $\mathcal P^k$ as any state supported on $U^d_\lambda\otimes V_\lambda$
-- statement:
--   Let $\lambda\in\mathrm{Par}(k,d)$ and $\rho$ a state with support on $U^d_\lambda\otimes V_\lambda$ ($P_\lambda\rho P_\lambda=\rho$). Then $\operatorname{dist}(\rho^k_\lambda,\mathcal P^k)\le\operatorname{dist}(\rho,\mathcal P^k)$: for every $\tau\in\mathcal P^k(\mathbb C^d)$ there is $\tau'\in\mathcal P^k(\mathbb C^d)$ with $\tfrac12\|\rho^k_\lambda-\tau'\|_1\le\tfrac12\|\rho-\tau\|_1$.
--
--   Differences from the source:
--   - correction: ρ^k_λ is closer to P^k than any other state supported on U^d_λ ⊗ V_λ → dist(ρ^k_λ, P^k) ≤ dist(ρ, P^k); reason: strict inequality is false: for λ = (k), d ≥ 2, ρ = |0⟩⟨0|^{⊗k} is supported on Sym^k = U^d_(k) ⊗ V_(k), differs from ρ^k_(k), and both lie in P^k (ρ^k_(k) = f_k(x_1), p. 11), so both distances are 0; the proof (pp. 10-11) proves ≤
--   - encoding: dist(·, P^k) = inf over P^k → for every τ ∈ P^k some τ′ ∈ P^k does at least as well; reason: equivalent to the inequality of infima
--   - encoding: support on U^d_λ ⊗ V_λ → P_λ ρ P_λ = ρ; reason: for a positive semidefinite ρ these are equivalent
--   - encoding: P^k(C^d) defined with probability measures → convex hull of the generating set (tensorPowMix); reason: the generating set is compact in finite dimension, so its convex hull (Carathéodory) is closed and equals the set of barycentres of probability measures; same set
--   - encoding: P_λ the projector onto U^d_λ ⊗ V_λ; dim V_λ, dim U^d_λ as representation dimensions → isoProj: orthogonal projector onto span{π c_λ v} (Young symmetrizer c_λ); dimV = #standard tableaux, dimU = #semistandard tableaux; reason: Schur–Weyl duality identifies the V_λ-isotypic component with U^d_λ ⊗ V_λ; the counts are the classical dimension formulas (p. 10 of the paper uses the second); same objects
-- source:
--   arXiv:quant-ph/0602130v4, Lemma IV.2, p. 10

import Mathlib
import Definitions.hex_f7.hex_62.Def_ArgmaxDeFinetti_Supplement_sepT
import Definitions.hex_b8.hex_84.Def_ArgmaxDeFinetti_Supplement_marginal
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_28.hex_83.Def_OneHalfDeFinetti_Symmetry
import Definitions.hex_85.hex_7a.Def_OneHalfDeFinetti_Young
import Definitions.hex_af.hex_53.Def_OneHalfDeFinetti_Werner

set_option autoImplicit false

open Matrix ArgmaxDeFinetti.Supplement
open scoped Kronecker ComplexConjugate

namespace OneHalfDeFinetti

/-- **Lemma IV.2** (Christandl, König, Mitchison, Renner, *One-and-a-half quantum de Finetti theorems*, arXiv:quant-ph/0602130v4, p. 10; corrected: `≤`). For `λ ∈ Par(k, d)` and every state `ρ` supported on
`U^d_λ ⊗ V_λ` (`P_λ ρ P_λ = ρ`), the distance of `ρ^k_λ` to `P^k(ℂ^d)` is at most that of `ρ`: for every `τ ∈ P^k`
there is `τ' ∈ P^k` with `‖ρ^k_λ − τ'‖ ≤ ‖ρ − τ‖` (half trace norm). -/
theorem lemma_IV_2 (d k : ℕ) (la : Fin d → ℕ) (hla : la ∈ Par k d)
    (ρ : Matrix (Fin k → Fin d) (Fin k → Fin d) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (hsupp : isoProj d k la * ρ * isoProj d k la = ρ) :
    ∀ τ ∈ tensorPowMix (Fin d) k, ∃ τ' ∈ tensorPowMix (Fin d) k,
      tdist (wernerExtreme d k la) τ' ≤ tdist ρ τ := by sorry

end OneHalfDeFinetti
