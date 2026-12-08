-- Prove2me | Theorems.hex_c2.hex_e5.Thm_FBConverseQC_classical_eq_113_115
-- name    : FBConverseQC.classical_eq_113_115
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:27.694942+00:00
-- url     : https://prove2.me/theorems/c2e5115e-d043-56bd-8043-e2468ee287a6
-- title:
--   Classical channels, Eqs. (113)-(115) (corrected: $\Omega$ closed under composition, as Proposition 4 requires): dephasing $\sigma_B$ does not increase $D^\Omega_\epsilon$
-- statement:
--   Let $\mathcal E$ be a classical channel ($\mathcal E\mathcal C_A=\mathcal E$, $\mathcal C_B\mathcal E=\mathcal E$) and $\Omega$ a class containing $\mathbf L$ and closed under composition. For every state $\rho_A$ and $\epsilon\in[0,1]$:
--   (a) for every state $\sigma_B$, $\beta^\Omega_\epsilon(\mathcal E\rho_{\tilde AA}\|\rho_{\tilde A}\sigma_B)\le\beta^\Omega_\epsilon(\mathcal E\rho_{\tilde AA}\|\rho_{\tilde A}\mathcal C_B(\sigma_B))$, i.e. $D^\Omega_\epsilon(\mathcal E\rho_{\tilde AA}\|\rho_{\tilde A}\sigma_B)\ge D^\Omega_\epsilon(\mathcal E\rho_{\tilde AA}\|\rho_{\tilde A}\sigma'_B)$ with $\sigma'_B=\mathcal C_B(\sigma_B)$ diagonal (113)-(115);
--   (b) hence $\beta^\Omega_\epsilon(\mathcal E,\rho_A)$ is the supremum over diagonal states $\sigma_B$ only, i.e. the optimisation over $\sigma_B$ can be restricted to classical states.
--
--   Differences from the source:
--   - correction: "for any class Ω containing L we have (by Proposition 4)" → Ω contains L and ClosedUnderComp Ω; reason: Proposition 4, which the step invokes, assumes Ω closed under composition (the classes L, LC1, PPT, ALL are, p. 3); excluded: classes containing L that are not closed under composition
--   - reading: "Therefore, we can also restrict the optimisation over σ_B to classical states" → clause (b): betaChan Ω ϵ E ρ = sup over diagonal states σ_B; reason: the consequence drawn in the text from (113)-(115)
--   - encoding: D^Ω_ϵ(Eρ_ÃA‖ρ_Ã σ_B) ≥ D^Ω_ϵ(Eρ_ÃA‖ρ_Ã σ′_B) → the equivalent statement about β = 2^{−D} (resp. β = 2^{−I}); reason: −log is strictly decreasing on (0,1] and −log 0 = +∞; the β form is equivalent and avoids the junk value Real.logb 2 0 = 0
--   - reading: ϵ an error probability → ϵ ∈ [0,1] as a hypothesis; reason: the paper’s range of ϵ (Theorem 22’s proof: ϵ_j ∈ [0,1]); outside it Definitions 1-3 are degenerate
--   - encoding: β^Ω_ϵ (Definition 3), an infimum that is +∞ when no measurement operation of Ω exists → an EReal-valued infimum; reason: Lean convention; a real infimum would give the junk value 0 on an empty set; same values on every instance of the paper
--   - encoding: finite-dimensional systems (each with a classical basis |i⟩, i = 1..dim) → nonempty finite index types ([Nonempty a], [Nonempty b] where a supremum or infimum over states occurs); reason: a system has dimension ≥ 1 in the paper; the instance only excludes the 0-dimensional case, which has no states
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Classical channels, Eqs. (113)-(115) (Section V B), p. 10

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting
import Definitions.hex_2e.hex_99.Def_FBConverseQC_Examples

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Section V B, Eqs. (113)-(115), p. 10: for a classical channel `E`
(`E C_A = E`, `C_B E = E`) and any class `Ω` containing `L` (and closed under composition, as
Proposition 4 requires), `D^Ω_ϵ(E ρ_{ÃA} ‖ ρ_Ã σ_B) ≥ D^Ω_ϵ(E ρ_{ÃA} ‖ ρ_Ã σ′_B)` with
`σ′_B = C_B(σ_B)` diagonal; hence the optimisation over `σ_B` can be restricted to classical
states. Stated at the `β` level. -/
theorem classical_eq_113_115 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty b] (Ω : OpClass) (hL : ClassContains Ω classL)
    (hcomp : ClosedUnderComp Ω) (E : QMap a b) (hE : IsCPTP E) (hcl : IsClassicalChannel E)
    (ρ : Matrix a a ℂ) (hρ : IsState ρ) (ϵ : ℝ) (hϵ0 : 0 ≤ ϵ) (hϵ1 : ϵ ≤ 1) :
    (∀ σ : Matrix b b ℂ, IsState σ →
        betaOmega Ω ϵ (idTensor a E (purif ρ)) (ρᵀ ⊗ₖ σ) ≤
          betaOmega Ω ϵ (idTensor a E (purif ρ)) (ρᵀ ⊗ₖ dephaseMap b σ)) ∧
      betaChan Ω ϵ E ρ = ⨆ σ : {σ : Matrix b b ℂ // IsState σ ∧ σ.IsDiag},
        betaOmega Ω ϵ (idTensor a E (purif ρ)) (ρᵀ ⊗ₖ σ.1) := by sorry

end FBConverseQC
