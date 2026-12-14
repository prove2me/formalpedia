-- Prove2me | Theorems.hex_76.hex_2d.Thm_CoupledLayerCodes_css_coupled_layer_eq5
-- name    : CoupledLayerCodes.css_coupled_layer_eq5
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:10.784766+00:00
-- url     : https://prove2.me/theorems/762d518e-f31f-5ed2-88f9-99f474463c6e
-- title:
--   The CSS coupled-layer terms $\alpha,\beta,\xi,\zeta$ commute and generate a stabilizer group (Eq. (5))
-- statement:
--   For valid CSS coupled-layer data ($\mathrm{CSS}_1$, $\mathrm{CSS}_2$, an X-type and a Z-type mapping cone on $\mathrm{CSS}_1$):
--   1. both parallelograms of Fig. 7 commute, e.g. $(\epsilon_z'^T\otimes\mathrm{id})(\delta'_1\otimes d_2^T)=(\epsilon_z^T\otimes d_2^T)(\delta_1\otimes\mathrm{id})$ (stated entrywise), so Fig. 7 is a chain complex: $\alpha(e_x,a_2)$, $\xi(a_1,q_2)$ are X-type, $\beta(e_z,b_2)$, $\zeta(b_1,q_2)$ are Z-type, and all four families pairwise commute;
--   2. $\xi(a_1,q_2)$ and $\zeta(b_1,q_2)$ belong to $\mathcal S_0$ and commute with the code switching, so they lie in the code-switched group $\mathcal S$;
--   3. hence $\mathcal S\supseteq\langle\alpha(e_x,a_2),\beta(e_z,b_2),\xi(a_1,q_2),\zeta(b_1,q_2)\rangle$ (Eq. (5)), and this group is a stabilizer group (every two elements commute).
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - reading: CSS codes over arbitrary bases, products such as ∏_{b₂∋q₂} over the stabilizers containing a qubit → CSSCode records δᵀ(q), dᵀ(q) as finite sets (IsValid: they are the transposes), i.e. every qubit lies in finitely many stabilizers; reason: the products in ξ, ζ (p. 8) are only Pauli operators when finite; every finite code is included, and no finiteness of the bases is assumed
--   - reading: "Fig. 7 is a chain complex and defines a CSS code" → the four families have the stated pure types and pairwise vanishing symplectic form (a CSS chain complex is exactly X-checks overlapping Z-checks evenly), plus the two parallelogram identities entrywise; reason: equivalent formulations for given bases
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, CSS coupled-layer stabilizer group, Eq. (5) (Sec. III A), p. 8

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS

namespace CoupledLayerCodes

/-- **The CSS coupled-layer stabilizer group, Eq. (5)** (arXiv:2608.10069v1, Sec. III A, pp. 8–9).
For valid CSS coupled-layer data:
1. the two parallelograms of Fig. 7 commute: `(ε'ᵀ_z ⊗ id)(δ'₁ ⊗ dᵀ₂) = (εᵀ_z ⊗ dᵀ₂)(δ₁ ⊗ id)` and
   likewise the bottom parallelogram (built from `ε_x`, `ε'_x`, `d'₁`, `δ₂`), entrywise as below, so Fig. 7 is a chain
   complex: `α, ξ` are X-type, `β, ζ` are Z-type and all four families pairwise commute;
2. `ξ(a₁, q₂)` and `ζ(b₁, q₂)` belong to `𝒮₀` and commute with the code switching `α, β`, hence lie
   in the switched group;
3. `𝒮 = ⟨α(e_x,a₂), β(e_z,b₂), ξ(a₁,q₂), ζ(b₁,q₂)⟩` is a stabilizer group (isotropic). -/
theorem css_coupled_layer_eq5 {A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz : Type*}
    (D : CSSCLData A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz) (hD : D.IsValid) :
    (∀ a1 q2 e b2, dot (D.KZ.ε' e) (D.KZ.δ' a1) * D.C2.d b2 q2 =
        dot (D.KZ.ε e) (D.C1.δ a1) * D.C2.d b2 q2) ∧
    (∀ b1 q2 e a2, dot (D.KX.ε' e) (D.KX.d' b1) * D.C2.δ a2 q2 =
        dot (D.KX.ε e) (D.C1.d b1) * D.C2.δ a2 q2) ∧
    (∀ e a2, IsPureType .X (D.α e a2)) ∧ (∀ a1 q2, IsPureType .X (D.ξ a1 q2)) ∧
    (∀ e b2, IsPureType .Z (D.β e b2)) ∧ (∀ b1 q2, IsPureType .Z (D.ζ b1 q2)) ∧
    (∀ P ∈ D.termSet, ∀ P' ∈ D.termSet, symp P P' = 0) ∧
    (∀ a1 q2, D.ξ a1 q2 ∈ D.S0) ∧ (∀ b1 q2, D.ζ b1 q2 ∈ D.S0) ∧
    (∀ a1 q2, D.ξ a1 q2 ∈ codeSwitch D.S0 D.switchSet) ∧
    (∀ b1 q2, D.ζ b1 q2 ∈ codeSwitch D.S0 D.switchSet) ∧
    D.group ≤ codeSwitch D.S0 D.switchSet ∧ IsIsotropic D.group := by sorry

end CoupledLayerCodes
