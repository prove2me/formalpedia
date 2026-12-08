-- Prove2me | Theorems.hex_49.hex_80.Thm_FBConverseQC_corollary_29
-- name    : FBConverseQC.corollary_29
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:10.327461+00:00
-- url     : https://prove2.me/theorems/498068f5-dd4c-57e5-a2ac-2f4bead91c06
-- title:
--   Corollary 29: $I^{\mathbf L}_\epsilon(\mathcal E,\rho_A)\le I^{\mathbf{LC1}}_\epsilon(\mathcal E,\rho_A)\le\chi_\epsilon(\mathcal E,\rho_A)$
-- statement:
--   For every channel $\mathcal E$, state $\rho_A$ and $\epsilon\in[0,1]$: $\beta^{\mathbf{LC1}}_\epsilon(\mathcal E,\rho_A)\le\beta^{\mathbf L}_\epsilon(\mathcal E,\rho_A)$ and $2^{-\chi_\epsilon(\mathcal E,\rho_A)}\le\beta^{\mathbf{LC1}}_\epsilon(\mathcal E,\rho_A)$; i.e. $I^{\mathbf L}_\epsilon(\mathcal E,\rho_A)\le I^{\mathbf{LC1}}_\epsilon(\mathcal E,\rho_A)\le\chi_\epsilon(\mathcal E,\rho_A)$ (126).
--
--   Differences from the source:
--   - encoding: I^L_ϵ ≤ I^LC1_ϵ ≤ χ_ϵ (126) → the equivalent statement about β = 2^{−D} (resp. β = 2^{−I}); reason: −log is strictly decreasing on (0,1] and −log 0 = +∞; the β form is equivalent and avoids the junk value Real.logb 2 0 = 0
--   - reading: ϵ an error probability → ϵ ∈ [0,1] as a hypothesis; reason: the paper’s range of ϵ (Theorem 22’s proof: ϵ_j ∈ [0,1]); outside it Definitions 1-3 are degenerate
--   - encoding: β^Ω_ϵ (Definition 3), an infimum that is +∞ when no measurement operation of Ω exists → an EReal-valued infimum; reason: Lean convention; a real infimum would give the junk value 0 on an empty set; same values on every instance of the paper
--   - encoding: finite-dimensional systems (each with a classical basis |i⟩, i = 1..dim) → nonempty finite index types ([Nonempty a], [Nonempty b] where a supremum or infimum over states occurs); reason: a system has dimension ≥ 1 in the paper; the instance only excludes the 0-dimensional case, which has no states
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Corollary 29, p. 10

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Corollary 29, p. 10, Eq. (126):
`I^L_ϵ(E, ρ_A) ≤ I^{LC1}_ϵ(E, ρ_A) ≤ χ_ϵ(E, ρ_A)`; stated at the `β` level
(`β^{LC1}_ϵ(E, ρ_A) ≤ β^L_ϵ(E, ρ_A)` and `betaChi ≤ β^{LC1}_ϵ(E, ρ_A)`). -/
theorem corollary_29 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty b] (E : QMap a b) (hE : IsCPTP E) (ρ : Matrix a a ℂ)
    (hρ : IsState ρ) (ϵ : ℝ) (hϵ0 : 0 ≤ ϵ) (hϵ1 : ϵ ≤ 1) :
    betaChan classLC1 ϵ E ρ ≤ betaChan classL ϵ E ρ ∧
      ((betaChi ϵ E ρ : ℝ) : EReal) ≤ betaChan classLC1 ϵ E ρ := by sorry

end FBConverseQC
