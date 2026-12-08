-- Prove2me | Theorems.hex_d0.hex_45.Thm_FBConverseQC_proposition_24
-- name    : FBConverseQC.proposition_24
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:16.865369+00:00
-- url     : https://prove2.me/theorems/d0458bca-2a3b-548f-8df9-829388f9be1a
-- title:
--   Proposition 24 (Primal SDP) (corrected: $\mathrm{Tr}_{\tilde A}$ in (97)): $\beta^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho_A)$ is the optimum of an SDP
-- statement:
--   For every channel $\mathcal E$, state $\rho_A$ and $\epsilon\in[0,1]$, the semidefinite program
--   $$\min\lambda\ \text{ over }(R_{\tilde AB},\lambda)\ \text{ s.t. }\ \mathrm{Tr}_{\tilde A}R\le\lambda1_B,\ \ \mathrm{Tr}\,R\,\mathcal E_{B|A}\Phi_{\tilde AA}\ge1-\epsilon,\ \ R\le\rho_{\tilde A}\otimes1_B,\ \ R\ge0\qquad(97)\text{-}(100)$$
--   attains its minimum $\lambda^*$, and $\beta^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho_A)=\lambda^*$; i.e. $I^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho_A)=-\log\lambda^*$ (96).
--
--   Differences from the source:
--   - encoding: I^ALL_ϵ(E, ρ_A) = −log min λ (96) → the equivalent statement about β = 2^{−D} (resp. β = 2^{−I}); reason: −log is strictly decreasing on (0,1] and −log 0 = +∞; the β form is equivalent and avoids the junk value Real.logb 2 0 = 0
--   - reading: min_{T,λ} λ with constraints in R_ÃB → minimum over (R, λ), attained; reason: the constraints are in R := ρ_Ã^{1/2} T ρ_Ã^{1/2} (p. 9, "Letting R_ÃB := …"); "min" asserts attainment, stated as a clause
--   - correction: Tr_A R_ÃB in (97) → ptraceLeft a b R, the partial trace over Ã; reason: typo: R acts on ÃB and the constraint is an operator inequality on B; no case is excluded
--   - reading: ϵ an error probability → ϵ ∈ [0,1] as a hypothesis; reason: the paper’s range of ϵ (Theorem 22’s proof: ϵ_j ∈ [0,1]); outside it Definitions 1-3 are degenerate
--   - encoding: finite-dimensional systems (each with a classical basis |i⟩, i = 1..dim) → nonempty finite index types ([Nonempty a], [Nonempty b] where a supremum or infimum over states occurs); reason: a system has dimension ≥ 1 in the paper; the instance only excludes the 0-dimensional case, which has no states
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Proposition 24 (Primal SDP), p. 9

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Proposition 24 (Primal SDP), p. 9, Eqs. (96)-(100):
`I^ALL_ϵ(E, ρ_A) = −log min_{R, λ} λ` subject to `Tr_Ã R_{ÃB} ≤ λ 1_B`,
`Tr R_{ÃB} E_{B|A} Φ_{ÃA} ≥ 1 − ϵ`, `R_{ÃB} ≤ ρ_Ã 1_B`, `R_{ÃB} ≥ 0`; stated at the `β` level:
the minimum is attained and equals `β^ALL_ϵ(E, ρ_A) = max_{σ_B} β^ALL_ϵ(E ρ_{ÃA} ‖ ρ_Ã σ_B)`. -/
theorem proposition_24 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b]
    (E : QMap a b) (hE : IsCPTP E) (ρ : Matrix a a ℂ) (hρ : IsState ρ) (ϵ : ℝ) (hϵ0 : 0 ≤ ϵ)
    (hϵ1 : ϵ ≤ 1) :
    ∃ p ∈ sdpPrimalFeas E ρ ϵ, (∀ q ∈ sdpPrimalFeas E ρ ϵ, p.2 ≤ q.2) ∧
      betaChanALL ϵ E ρ = p.2 := by sorry

end FBConverseQC
