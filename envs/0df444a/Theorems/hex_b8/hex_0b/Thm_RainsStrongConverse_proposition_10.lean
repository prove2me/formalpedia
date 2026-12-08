-- Prove2me | Theorems.hex_b8.hex_0b.Thm_RainsStrongConverse_proposition_10
-- name    : RainsStrongConverse.proposition_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:36:24.766964+00:00
-- url     : https://prove2.me/theorems/b80bd62c-35cf-511f-b175-41425f3daca5
-- title:
--   Proposition 10 — $I_c(\mathcal N)=R(\mathcal N)$ for every generalized dephasing channel
-- statement:
--   Let $\mathcal N$ be a generalized dephasing channel of the form (82): $d\ge1$, arbitrary unit vectors $|\psi_x\rangle_E$ ($x=0,\dots,d-1$) and $\mathcal N(\rho)=\operatorname{tr}_E(U\rho U^\dagger)$ with $U=\sum_x|x\rangle_B\langle x|_A\otimes|\psi_x\rangle_E$. Then
--   $$I_c(\mathcal N)=R(\mathcal N).$$
--
--   Differences from the source:
--   - encoding: N given by its isometric extension (82) → N given by its action (5), |x⟩⟨y| ↦ ⟨ψ_y|ψ_x⟩ |x⟩⟨y|, on ℂ^d with the standard basis; reason: (5) is tr_E(U · U†) for the U of (82) (p. 2); same channels
--   - encoding: real-valued quantities, with +∞ where a support condition fails → EReal values for D, D̃α, R, R̃α, I_c and the capacities; reason: Lean convention; extended reals carry +∞ and keep empty infima/suprema from defaulting to 0; same instances
--   - encoding: sup over finite reference systems R (pure φ_RA for I_c, states ρ_RA otherwise) → sup over R = ℂ^k, k ∈ ℕ; reason: every finite system is some ℂ^k up to relabelling, which changes no entropy or divergence value; same instances
-- source:
--   Tomamichel, Wilde, Winter, Strong Converse Rates for Quantum Communication, arXiv:1406.2946v4, Proposition 10, p. 9

import Mathlib
import Definitions.hex_46.hex_59.Def_RainsStrongConverse_Entropies
import Definitions.hex_16.hex_2b.Def_RainsStrongConverse_Codes
import Definitions.hex_d3.hex_9c.Def_RainsStrongConverse_Examples
open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace RainsStrongConverse

/-- arXiv:1406.2946v4, Proposition 10 (p. 9): for every generalized dephasing channel `N` of the
form (82) (`d ≥ 1`, arbitrary unit vectors `|ψ_x⟩_E`), `I_c(N) = R(N)`. -/
theorem proposition_10 {e : Type} [Fintype e] [DecidableEq e] {d : ℕ} (hd : 0 < d)
    (ψ : Fin d → e → ℂ) (hψ : ∀ x, IsUnitVec (ψ x)) :
    coherentInfo (dephasingChannel ψ) = rainsInfo (dephasingChannel ψ) := by sorry

end RainsStrongConverse
