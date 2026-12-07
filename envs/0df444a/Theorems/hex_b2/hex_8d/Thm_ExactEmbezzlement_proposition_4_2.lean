-- Prove2me | Theorems.hex_b2.hex_8d.Thm_ExactEmbezzlement_proposition_4_2
-- name    : ExactEmbezzlement.proposition_4_2
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-07T09:26:30.120574+00:00
-- url     : https://prove2.me/theorems/b28dfd13-e6c2-511b-83fe-9671bfa9b1dd
-- title:
--   Proposition 4.2 — the modular group on the Cuntz isometries (corrected: $\sigma^\psi_t(V_j)=\alpha_j^{2it}V_j$)
-- statement:
--   Let $(R,\psi)$ be a monopartite exact embezzlement protocol for $\varphi$ in $(M,H)$ with $\psi$ cyclic and separating for $M$, and $V_j=R_{j0}^*$. For every $t\in\mathbb R$ and $j$,
--   $$\sigma^\psi_t(V_j)=\Delta_\psi^{it}V_j\Delta_\psi^{-it}=\alpha_j^{2it}\,V_j .$$
--   The modular automorphism group therefore acts on the generators by phases, which drives the type computations of Section 4.
--
--   Differences from the source:
--   - correction: σ^ψ_t(V_j) = α_j^{−2it} V_j → σ^ψ_t(V_j) = α_j^{2it} V_j; reason: by (4.1) with μ = j, ν = ∅, Δ_ψ(V_jψ) = α_j² V_jψ, so Δ_ψ^{it}V_jψ = α_j^{2it}V_jψ (the proof writes α_j^{−2it}); as printed the claim fails whenever α_j^{4it} ≠ 1 (DISPROOF.md)
--   - encoding: Δ_ψ^{it} → every unitary group U satisfying `IsModularUnitaryGroup` (analytic continuation to Δ_ψ at z = −i); reason: this characterizes Δ_ψ^{it} = exp(it log Δ_ψ); existence is `modular_objects_exist`
-- source:
--   Harris, Self-testing of exact entanglement embezzlement, arXiv:2605.22713v2, Proposition 4.2, p. 24 (PDF page 24)

import Mathlib
import Definitions.hex_22.hex_7a.Def_ExactEmbezzlement_Protocol
import Definitions.hex_03.hex_1c.Def_ExactEmbezzlement_Support
import Definitions.hex_07.hex_02.Def_ExactEmbezzlement_Modular

open scoped InnerProductSpace

namespace ExactEmbezzlement

/-- Proposition 4.2 (arXiv:2605.22713v2, p. 24), corrected sign: for a monopartite protocol with
`ψ` cyclic and separating for `M` and `V_j = R_{j0}^*`, the modular automorphism group
`σ^ψ_t(X) = Δ_ψ^{it} X Δ_ψ^{-it}` satisfies `σ^ψ_t(V_j) = α_j^{2it} V_j` (printed: `α_j^{-2it}`). -/
theorem proposition_4_2 {d : ℕ} (φ : SchmidtState d) {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (M : VonNeumannAlgebra H)
    (R : BlockMat d H) (ψ : H) (hR : IsMonopartite M φ R ψ)
    (hcyc : IsCyclic (M : Set (H →L[ℂ] H)) ψ) (hsep : IsSeparating (M : Set (H →L[ℂ] H)) ψ)
    (U : ℝ → H →L[ℂ] H) (hU : IsModularUnitaryGroup (M : Set (H →L[ℂ] H)) ψ U) :
    ∀ (t : ℝ) (j : Fin d), modularAut U t (star (R j φ.zero)) =
      (((φ.α j : ℝ) : ℂ) ^ ((2 : ℂ) * Complex.I * (t : ℂ))) • star (R j φ.zero) := by sorry

end ExactEmbezzlement
