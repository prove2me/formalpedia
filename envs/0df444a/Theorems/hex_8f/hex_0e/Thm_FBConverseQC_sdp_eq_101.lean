-- Prove2me | Theorems.hex_8f.hex_0e.Thm_FBConverseQC_sdp_eq_101
-- name    : FBConverseQC.sdp_eq_101
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:26:13.326086+00:00
-- url     : https://prove2.me/theorems/8f0e7220-1f8a-5ad2-b1f4-a190444f6323
-- title:
--   SDP for the optimised bound, Eq. (101): $\max_{\rho_A}I^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho_A)$ is a semidefinite program (joint minimisation over $(\rho_A,R,\lambda)$, attained)
-- statement:
--   For every channel $\mathcal E$ and $\epsilon\in[0,1]$, the joint program
--   $$\min\lambda\ \text{ over }(\rho_A,R_{\tilde AB},\lambda)\ \text{ s.t. }\ \rho_A\ge0,\ \mathrm{Tr}\,\rho_A=1\ \text{ and (97)-(100) with }\rho_{\tilde A}=\rho_A^T$$
--   (whose constraints are affine linear matrix inequalities in $(\rho_A,R,\lambda)$) attains its minimum $\lambda^*$ at some $(\rho^*,R^*,\lambda^*)$; moreover $\inf_{\rho_A}\beta^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho_A)=\lambda^*=\beta^{\mathbf{ALL}}_\epsilon(\mathcal E,\rho^*)$, so the maximum in (44)/(101) is attained at $\rho^*$ and equals $-\log\lambda^*$.
--
--   Differences from the source:
--   - reading: "the bound max_{ρ_A} I^ALL_ϵ(E, ρ_A) (101) from Theorem 18 is also a semidefinite program" → the joint minimisation of λ over states ρ and (R, λ) ∈ sdpPrimalFeas E ρ ϵ attains its minimum λ*, which equals inf_ρ β^ALL_ϵ(E, ρ) and β^ALL_ϵ(E, ρ*); reason: "is an SDP" means the optimum is the value of a semidefinite program; the constraints of sdpPrimalFeas are affine LMIs in (ρ, R, λ) by inspection of the definition, which is recorded in the docstring rather than as a predicate
--   - encoding: max_ρ I^ALL_ϵ(E, ρ_A) = −log λ* → the equivalent statement about β = 2^{−D} (resp. β = 2^{−I}); reason: −log is strictly decreasing on (0,1] and −log 0 = +∞; the β form is equivalent and avoids the junk value Real.logb 2 0 = 0
--   - reading: ϵ an error probability → ϵ ∈ [0,1] as a hypothesis; reason: the paper’s range of ϵ (Theorem 22’s proof: ϵ_j ∈ [0,1]); outside it Definitions 1-3 are degenerate
--   - encoding: finite-dimensional systems (each with a classical basis |i⟩, i = 1..dim) → nonempty finite index types ([Nonempty a], [Nonempty b] where a supremum or infimum over states occurs); reason: a system has dimension ≥ 1 in the paper; the instance only excludes the 0-dimensional case, which has no states
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, SDP for the optimised bound, Eq. (101) (Section V A), p. 9

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Section V A, Eq. (101), p. 9: since the constraints on `ρ_A` are semidefinite,
the optimised bound `max_{ρ_A} I^ALL_ϵ(E, ρ_A)` is itself a semidefinite program: the joint
minimisation of `λ` over `(ρ_A, R_{ÃB}, λ)` subject to `ρ_A ≥ 0`, `Tr ρ_A = 1` and (97)-(100)
(affine linear matrix inequalities in `(ρ_A, R, λ)`) attains its minimum `λ*`, which equals
`inf_{ρ_A} β^ALL_ϵ(E, ρ_A)` and is attained at the optimal `ρ_A*` (`β` level). -/
theorem sdp_eq_101 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty a] [Nonempty b] (E : QMap a b) (hE : IsCPTP E) (ϵ : ℝ)
    (hϵ0 : 0 ≤ ϵ) (hϵ1 : ϵ ≤ 1) :
    ∃ p : Matrix a a ℂ × (Matrix (a × b) (a × b) ℂ × ℝ),
      IsState p.1 ∧ p.2 ∈ sdpPrimalFeas E p.1 ϵ ∧
      (∀ q : Matrix a a ℂ × (Matrix (a × b) (a × b) ℂ × ℝ),
        IsState q.1 → q.2 ∈ sdpPrimalFeas E q.1 ϵ → p.2.2 ≤ q.2.2) ∧
      (⨅ ρ : {ρ : Matrix a a ℂ // IsState ρ}, betaChanALL ϵ E ρ.1) = p.2.2 ∧
      betaChanALL ϵ E p.1 = p.2.2 := by sorry

end FBConverseQC
