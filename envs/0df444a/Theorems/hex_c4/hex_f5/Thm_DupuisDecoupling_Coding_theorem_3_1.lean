-- Prove2me | Theorems.hex_c4.hex_f5.Thm_DupuisDecoupling_Coding_theorem_3_1
-- name    : DupuisDecoupling.Coding.theorem_3_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-09T12:52:18.372797+00:00
-- url     : https://prove2.me/theorems/c4f5c79f-2875-5226-82e8-a39e09f3a2b7
-- title:
--   Theorem 3.1 (Uhlmann): $F(\rho^A,\sigma^A)=\max_{V^{B\to C}}|\langle\psi|V^\dagger|\phi\rangle|$ over partial isometries
-- statement:
--   Let $\rho^A,\sigma^A$ be states and $|\psi\rangle^{AB}$, $|\phi\rangle^{AC}$ purifications of $\rho^A$ and $\sigma^A$ (the purifying systems $B$ and $C$ need not be isomorphic). Then
--   $$F(\rho^A,\sigma^A)=\max_{V^{B\to C}}\big|\langle\psi|V^\dagger|\phi\rangle\big|,\qquad(3.1)$$
--   the maximum over all partial isometries $V:B\to C$, with $V^\dagger$ acting on $C$ and the identity on $A$. The maximum is attained.
--
--   Differences from the source:
--   - encoding: max over partial isometries → IsGreatest of the set of values |⟨ψ|(𝕀 ⊗ V†)|ϕ⟩| over partial isometries V : c → b matrices; reason: IsGreatest says the value F is attained by some partial isometry and bounds all of them, which is the meaning of max
-- source:
--   Dupuis, The decoupling approach to quantum information theory, arXiv:1004.1641v1, Theorem 3.1, p. 33

import Mathlib
import Definitions.hex_30.hex_67.Def_WildeQIT_fidelity
import Definitions.hex_a1.hex_50.Def_WildeQIT_IsDensityOperator
import Definitions.hex_73.hex_e7.Def_DupuisDecoupling_Coding_Basic

/-!
Dupuis, *The decoupling approach to quantum information theory*, arXiv:1004.1641v1, Theorem 3.1,
p. 33 (PDF 45).

"Theorem 3.1 (Uhlmann). Let ρ^A and σ^A be two quantum states, and let |ψ⟩^{AB} and |ϕ⟩^{AC} be
purifications of ρ^A and σ^A respectively (the purifying systems B and C need not be isomorphic).
Then, F(ρ^A, σ^A) = max_{V^{B→C}} |⟨ψ|V†|ϕ⟩| (3.1) where the maximization is over all partial
isometries from B to C."

`⟨ψ|V†|ϕ⟩ = ⟨ψ|(𝕀^A ⊗ V†)|ϕ⟩`; `F(ρ, σ) = ‖√ρ√σ‖₁` (Definition 2.1). The maximum is stated as
`IsGreatest`: `F(ρ, σ)` is attained by some partial isometry and bounds all of them.
-/

open Matrix
open scoped Kronecker

namespace DupuisDecoupling.Coding

/-- **Theorem 3.1 (Uhlmann).** `F(ρ, σ) = max_{V^{B→C}} |⟨ψ|V†|ϕ⟩|` over partial isometries
`V : B → C`, for purifications `ψ ∈ A ⊗ B` of `ρ` and `ϕ ∈ A ⊗ C` of `σ`. -/
theorem theorem_3_1 {a b c : Type} [Fintype a] [DecidableEq a] [Fintype b] [Fintype c]
    (ρ σ : Matrix a a ℂ) (hρ : WildeQIT.IsDensityOperator ρ) (hσ : WildeQIT.IsDensityOperator σ)
    (ψ : a × b → ℂ) (ϕ : a × c → ℂ) (hψ : IsPurification ρ ψ) (hϕ : IsPurification σ ϕ) :
    IsGreatest {t : ℝ | ∃ V : Matrix c b ℂ, DupuisDecoupling.Decoupling.IsPartialIsometry V ∧
        t = ‖star ψ ⬝ᵥ (((1 : Matrix a a ℂ) ⊗ₖ Vᴴ) *ᵥ ϕ)‖}
      (WildeQIT.rootFidelity ρ σ) := by sorry

end DupuisDecoupling.Coding
