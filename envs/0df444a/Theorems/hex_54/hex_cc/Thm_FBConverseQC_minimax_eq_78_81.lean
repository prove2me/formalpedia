-- Prove2me | Theorems.hex_54.hex_cc.Thm_FBConverseQC_minimax_eq_78_81
-- name    : FBConverseQC.minimax_eq_78_81
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:25:22.293897+00:00
-- url     : https://prove2.me/theorems/54cc5b54-f8ee-5831-8943-866f7c457a95
-- title:
--   Minimax form of the bound (corrected: $\mathrm{Tr}_{\tilde A}$ in (81)): $\sup_{\sigma_B}\beta^\Omega_\epsilon=\inf_T\beta^*(T,\rho_{\tilde A})$, Eqs. (78)-(81)
-- statement:
--   Let $\Omega$ be a class whose test set $\mathbf T^\Omega(\tilde A{:}B)$ is convex, $\mathcal E$ a channel, $\rho_A$ a state and $\epsilon\in[0,1]$. Then
--   (a) $\sigma_B\mapsto\beta^\Omega_\epsilon(\mathcal E\rho_{\tilde AA}\|\rho_{\tilde A}\sigma_B)$ is concave on $\mathrm{states}(B)$;
--   (b) $\sup_{\sigma_B}\beta^\Omega_\epsilon(\mathcal E\rho_{\tilde AA}\|\rho_{\tilde A}\sigma_B)=\inf\{\beta^*(T,\rho_{\tilde A}):T\in\mathbf T^\Omega(\tilde A{:}B),\ \mathrm{Tr}\,T\mathcal E\rho_{\tilde AA}\ge1-\epsilon\}$ (78)-(79);
--   (c) for every test $T$, $\beta^*(T,\rho_{\tilde A})=\sup_{\sigma_B}\mathrm{Tr}\,T(\rho_{\tilde A}\otimes\sigma_B)=\|\mathrm{Tr}_{\tilde A}T(\rho_{\tilde A}\otimes1_B)\|_\infty$ (80)-(81), written as the largest eigenvalue $\min\{\lambda:\lambda1_B\ge\mathrm{Tr}_{\tilde A}[(\rho_{\tilde A}^{1/2}\otimes1)T(\rho_{\tilde A}^{1/2}\otimes1)]\}$.
--
--   Differences from the source:
--   - correction: ‖Tr_A T_ÃB ρ_Ã‖_∞ (81) → the largest eigenvalue of Tr_Ã[(ρ_Ã^{1/2} ⊗ 1) T (ρ_Ã^{1/2} ⊗ 1)]; reason: typo: T acts on ÃB, so the partial trace leaving an operator on B is over Ã (as in (94)-(95), where R = ρ_Ã^{1/2} T ρ_Ã^{1/2}); Tr_Ã T(ρ_Ã ⊗ 1) and the sandwiched form are equal by cyclicity on Ã and the latter is positive semidefinite; no case is excluded
--   - reading: "the set of tests satisfying α(T, ρ_Ã) ≤ ϵ [is] convex" (invoked for von Neumann’s minimax theorem) → hypothesis Convex ℝ (testSet Ω a b); reason: the premise the paper itself uses; it holds for L, LC1, PPT and ALL (p. 3: "closed under convex combination")
--   - reading: min over T in (78), max over σ_B in (78) and (80) → supremum / infimum (⨆ / ⨅); reason: attainment is not established at this point of the paper; the supremum is the value of the maximum whenever it is attained
--   - encoding: ‖X‖_∞ of a positive semidefinite X → lambdaMax X = min{λ : λ1 ≥ X}, as in (95); reason: for positive semidefinite X both are the largest eigenvalue
--   - encoding: concavity of σ ↦ β^Ω_ϵ(…‖ρ_Ã σ) → ConcaveOn of the EReal value’s toReal; reason: the value is real on all of states(B) when some test of Ω is feasible and +∞ on all of it otherwise (feasibility does not depend on σ); toReal is then the value, resp. constant
--   - reading: ϵ an error probability → ϵ ∈ [0,1] as a hypothesis; reason: the paper’s range of ϵ (Theorem 22’s proof: ϵ_j ∈ [0,1]); outside it Definitions 1-3 are degenerate
--   - encoding: β^Ω_ϵ (Definition 3), an infimum that is +∞ when no measurement operation of Ω exists → an EReal-valued infimum; reason: Lean convention; a real infimum would give the junk value 0 on an empty set; same values on every instance of the paper
--   - encoding: finite-dimensional systems (each with a classical basis |i⟩, i = 1..dim) → nonempty finite index types ([Nonempty a], [Nonempty b] where a supremum or infimum over states occurs); reason: a system has dimension ≥ 1 in the paper; the instance only excludes the 0-dimensional case, which has no states
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Minimax form of the bound, Eqs. (78)-(81) (Section V), p. 8

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Section V, Eqs. (78)-(81), p. 8: for a class `Ω` whose test set
`T^Ω(Ã:B)` is convex, (a) `σ_B ↦ β^Ω_ϵ(E ρ_{ÃA} ‖ ρ_Ã σ_B)` is concave on `states(B)`;
(b) `max_{σ_B} β^Ω_ϵ(E ρ_{ÃA} ‖ ρ_Ã σ_B) = min β*(T, ρ_Ã)` over `T ∈ T^Ω(Ã:B)` with
`Tr T E ρ_{ÃA} ≥ 1 − ϵ` (as sup / inf); (c) for every test, `β*(T, ρ_Ã) = ‖Tr_Ã T (ρ_Ã ⊗ 1_B)‖_∞`,
written as the largest eigenvalue of the positive semidefinite operator
`Tr_Ã[(ρ_Ã^{1/2} ⊗ 1) T (ρ_Ã^{1/2} ⊗ 1)]`. The value in (a) is real on all of `states(B)` or `+∞` on
all of it (when no test of `Ω` is feasible), so concavity of `toReal` is concavity of `β^Ω`. -/
theorem minimax_eq_78_81 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty b] (Ω : OpClass)
    (hconv : Convex ℝ (testSet Ω a b)) (E : QMap a b) (hE : IsCPTP E) (ρ : Matrix a a ℂ)
    (hρ : IsState ρ) (ϵ : ℝ) (hϵ0 : 0 ≤ ϵ) (hϵ1 : ϵ ≤ 1) :
    ConcaveOn ℝ {σ : Matrix b b ℂ | IsState σ}
        (fun σ => (betaOmega Ω ϵ (idTensor a E (purif ρ)) (ρᵀ ⊗ₖ σ)).toReal) ∧
    betaChan Ω ϵ E ρ = ⨅ T ∈ testSet Ω a b, ⨅ (_ : 1 - ϵ ≤ (T * idTensor a E (purif ρ)).trace.re),
        ((betaStar T ρ : ℝ) : EReal) ∧
    ∀ T : Matrix (a × b) (a × b) ℂ, IsTest T →
      betaStar T ρ = lambdaMax (ptraceLeft a b
        ((msqrt ρᵀ ⊗ₖ (1 : Matrix b b ℂ)) * T * (msqrt ρᵀ ⊗ₖ (1 : Matrix b b ℂ)))) := by sorry

end FBConverseQC
