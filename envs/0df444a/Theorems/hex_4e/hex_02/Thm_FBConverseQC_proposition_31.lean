-- Prove2me | Theorems.hex_4e.hex_02.Thm_FBConverseQC_proposition_31
-- name    : FBConverseQC.proposition_31
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:27:30.458406+00:00
-- url     : https://prove2.me/theorems/4e02bf19-7e0f-5b1f-8426-caf4f954f0f6
-- title:
--   Proposition 31 (generalized to one covariant unitary pair; corrected: $\Omega$ closed under composition): covariance leaves $D^\Omega_\epsilon$ and $I^\Omega_\epsilon$ invariant
-- statement:
--   Let $U$ on $A$ and $V$ on $B$ be unitaries with $\mathcal E(U\tau U^\dagger)=V\mathcal E(\tau)V^\dagger$ for all $\tau$ (so $g_A\tau=U\tau U^\dagger$, $g_B\tau=V\tau V^\dagger$, $g_{\tilde A}\tau=U^*\tau U^T$). For every class $\Omega$ containing $\mathbf L$ and closed under composition, every state $\rho_A$ and $\epsilon\in[0,1]$:
--   (a) for every state $\sigma_B$, $\beta^\Omega_\epsilon\big(\mathcal E_{B|A}\,g_{\tilde A}g_A\rho_{\tilde AA}\,\|\,g_{\tilde A}g_B(\rho_{\tilde A}\sigma_B)\big)=\beta^\Omega_\epsilon(\mathcal E\rho_{\tilde AA}\|\rho_{\tilde A}\sigma_B)$, i.e. (144);
--   (b) $\beta^\Omega_\epsilon(\mathcal E,U\rho_AU^\dagger)=\beta^\Omega_\epsilon(\mathcal E,\rho_A)$, i.e. $I^\Omega_\epsilon(\mathcal E,g_A\rho_A)=I^\Omega_\epsilon(\mathcal E,\rho_A)$.
--   For a group $G$ with unitary representations $U(g)$, $V(g)$ and $G$-covariant $\mathcal E$ this applies to every $g$.
--
--   Differences from the source:
--   - generalization: a group G with unitary representations U(g), V(g) and G-covariance (143), for all g ∈ G → a single pair of unitaries (U, V) with E(U τ U†) = V E(τ) V†; reason: covariance for (U, V) implies it for (U†, V†) (substitute τ ↦ U† τ U), which is all the inverse step of the proof uses; taking U = U(g), V = V(g) gives the printed statement for each g
--   - correction: "For any Ω ⊇ L" → Ω contains L and ClosedUnderComp Ω; reason: the proof uses Corollary 5, which carries Proposition 4’s hypothesis that Ω is closed under composition (true for L, LC1, PPT, ALL, p. 3); excluded: classes containing L that are not closed under composition
--   - encoding: D^Ω_ϵ(…) = D^Ω_ϵ(…) (144) and I^Ω_ϵ(E, g_A ρ_A) = I^Ω_ϵ(E, ρ_A) → the equivalent statement about β = 2^{−D} (resp. β = 2^{−I}); reason: −log is strictly decreasing on (0,1] and −log 0 = +∞; the β form is equivalent and avoids the junk value Real.logb 2 0 = 0
--   - reading: ϵ an error probability → ϵ ∈ [0,1] as a hypothesis; reason: the paper’s range of ϵ (Theorem 22’s proof: ϵ_j ∈ [0,1]); outside it Definitions 1-3 are degenerate
--   - encoding: β^Ω_ϵ (Definition 3), an infimum that is +∞ when no measurement operation of Ω exists → an EReal-valued infimum; reason: Lean convention; a real infimum would give the junk value 0 on an empty set; same values on every instance of the paper
--   - encoding: finite-dimensional systems (each with a classical basis |i⟩, i = 1..dim) → nonempty finite index types ([Nonempty a], [Nonempty b] where a supremum or infimum over states occurs); reason: a system has dimension ≥ 1 in the paper; the instance only excludes the 0-dimensional case, which has no states
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Proposition 31, p. 11

import Mathlib
import Definitions.hex_12.hex_d4.Def_FBConverseQC_HypothesisTesting
import Definitions.hex_2e.hex_99.Def_FBConverseQC_Examples

open Matrix
open scoped ComplexOrder Kronecker

namespace FBConverseQC

/-- arXiv:1210.4722v2, Proposition 31, p. 11, Eq. (144) (generalized to one covariant pair of
unitaries; `g_Ã τ = U^* τ Uᵀ`, `g_A τ = U τ U†`, `g_B τ = V τ V†`): for `E` with
`E(U τ U†) = V E(τ) V†` and any class `Ω ⊇ L` (closed under composition, as Corollary 5 requires),
`D^Ω_ϵ(E g_Ã g_A ρ_{ÃA} ‖ g_Ã g_B ρ_Ã σ_B) = D^Ω_ϵ(E ρ_{ÃA} ‖ ρ_Ã σ_B)` and
`I^Ω_ϵ(E, g_A ρ_A) = I^Ω_ϵ(E, ρ_A)`; stated at the `β` level. -/
theorem proposition_31 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Nonempty b] (U : Matrix a a ℂ) (hU : U ∈ Matrix.unitaryGroup a ℂ)
    (V : Matrix b b ℂ) (hV : V ∈ Matrix.unitaryGroup b ℂ) (E : QMap a b) (hE : IsCPTP E)
    (hcov : IsCovariantPair U V E) (Ω : OpClass) (hL : ClassContains Ω classL)
    (hcomp : ClosedUnderComp Ω) (ρ : Matrix a a ℂ) (hρ : IsState ρ) (ϵ : ℝ) (hϵ0 : 0 ≤ ϵ)
    (hϵ1 : ϵ ≤ 1) :
    (∀ σ : Matrix b b ℂ, IsState σ →
        betaOmega Ω ϵ (idTensor a E ((U.map star ⊗ₖ U) * purif ρ * (Uᵀ ⊗ₖ star U)))
            ((U.map star ⊗ₖ V) * (ρᵀ ⊗ₖ σ) * (Uᵀ ⊗ₖ star V)) =
          betaOmega Ω ϵ (idTensor a E (purif ρ)) (ρᵀ ⊗ₖ σ)) ∧
      betaChan Ω ϵ E (U * ρ * star U) = betaChan Ω ϵ E ρ := by sorry

end FBConverseQC
