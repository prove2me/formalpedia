-- Prove2me | Theorems.hex_94.hex_5f.Thm_RenyiCMI_near_one_monotonicity
-- name    : RenyiCMI.near_one_monotonicity
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:52:08.815746+00:00
-- url     : https://prove2.me/theorems/945f37f2-88ee-5fc8-a198-96d26b665524
-- title:
--   Appendix E.1: if $V(\rho,\tau,\omega,\theta)>0$, every ordering of $\Delta_\alpha$ is non-decreasing in $\alpha$ near $\alpha=1$
-- statement:
--   Let $\rho_{ABC},\tau_{AC},\theta_{BC},\omega_C$ be positive definite states with tripartite information variance $V(\rho,\tau,\omega,\theta)=\operatorname{Tr}\rho[\log\rho-\log\tau-\log\theta+\log\omega-\Delta]^2>0$ (E.23). Then there is $\delta>0$ such that for every ordering $\Delta_\alpha\le\Delta_\beta$ whenever $\alpha\le\beta$ lie in $(1-\delta,1+\delta)\setminus\{1\}$.
--
--   Differences from the source:
--   - reading: "If V > 0 … as long as γ is very near to zero … the monotonicity holds in such a regime. A development similar … establishes the other variations of (8.1)" → ∃ δ > 0 (depending on the four states) such that Δ_α ≤ Δ_β for all α ≤ β in (1 − δ, 1 + δ) ∖ {1}, for each of the six orderings; reason: the regime is a punctured neighbourhood of α = 1; every ordering is a palindromic product with the same second-order coefficient V; the sandwiched sketch is not part of this item
--   - encoding: states ρ ∈ S(H) on finite-dimensional Hilbert spaces H_A, H_B, H_C → matrices over finite types with WildeQIT.IsDensityOperator (PSD, trace one); tripartite operators on A × (B × C); reason: finite-dimensional, the same objects (p. 5)
--   - encoding: S(H)++ → Matrix.PosDef together with WildeQIT.IsDensityOperator; reason: the same set (p. 5)
--   - encoding: powers and logarithms of PSD operators with generalized inverses and implicit identities (p. 6, p. 8) → gpow X p = cfc (x ↦ if x = 0 then 0 else x^p), mlog = cfc Real.log, embeddings onAC / onBC / onC = I ⊗ ·; supports compared as ranges of the embedded operators; reason: exactly the convention of Section 3 (X^0 = support projection, log 0 := 0 on the kernel, natural log)
--   - encoding: Δ_α(ρ, X, Y, Z) / Δ̃_α(ρ, X, Y, Z), the variant fixed by the order of the last three arguments → deltaα o ρ τ ω θ α / deltaTα o ρ τ ω θ α with an explicit o : Ordering and fixed argument roles ρ, τ_AC, ω_C, θ_BC; reason: the paper identifies each variant by the operator ordering of its last three arguments (p. 14); same quantity
--   - encoding: real Rényi quantities (α−1)⁻¹ log Q, with the value ±∞ possible → EReal-valued (α−1)⁻¹ · elog Q with elog 0 = −∞; infima and suprema in EReal; reason: Lean convention; equal to the paper's value wherever it is finite; no default value enters
-- source:
--   M. Berta, K. P. Seshadreesan, M. M. Wilde, Rényi generalizations of the conditional quantum mutual information, arXiv:1403.6102v6, Appendix E.1: monotonicity in α near α = 1, p. 44 (PDF 44)

import Mathlib
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_15.hex_c5.Def_MomentPolytopes_QuantumFunctionals_RelativeEntropy
import Definitions.hex_3d.hex_33.Def_RenyiCMI_Basic
import Definitions.hex_dd.hex_4b.Def_RenyiCMI_Core
import Definitions.hex_9b.hex_f3.Def_RenyiCMI_Optimized

namespace RenyiCMI

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

/-- **Appendix E.1: monotonicity in α near α = 1** (arXiv:1403.6102v6, p. 44). For positive
definite `ρ_ABC, τ_AC, θ_BC, ω_C` with tripartite information variance `V(ρ, τ, ω, θ) > 0` (E.23),
there is `δ > 0` such that, for every ordering, `Δ_α ≤ Δ_β` whenever `α ≤ β` lie in
`(1 − δ, 1 + δ) ∖ {1}`. -/
theorem near_one_monotonicity {A B C : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype C] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) (hρ : WildeQIT.IsDensityOperator ρ)
    (τ : Matrix (A × C) (A × C) ℂ) (hτ : WildeQIT.IsDensityOperator τ)
    (θ : Matrix (B × C) (B × C) ℂ) (hθ : WildeQIT.IsDensityOperator θ)
    (ω : Matrix C C ℂ) (hω : WildeQIT.IsDensityOperator ω)
    (hρpd : ρ.PosDef) (hτpd : τ.PosDef) (hθpd : θ.PosDef) (hωpd : ω.PosDef) (hV : 0 < variance ρ τ ω θ) :
    ∃ δ > 0, ∀ (o : Ordering) (α β : ℝ), α ∈ Set.Ioo (1 - δ) (1 + δ) →
      β ∈ Set.Ioo (1 - δ) (1 + δ) → α ≠ 1 → β ≠ 1 → α ≤ β →
        deltaα o ρ τ ω θ α ≤ deltaα o ρ τ ω θ β := by sorry

end RenyiCMI
