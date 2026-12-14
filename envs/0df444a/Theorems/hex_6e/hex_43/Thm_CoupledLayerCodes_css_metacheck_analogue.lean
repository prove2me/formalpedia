-- Prove2me | Theorems.hex_6e.hex_43.Thm_CoupledLayerCodes_css_metacheck_analogue
-- name    : CoupledLayerCodes.css_metacheck_analogue
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:09.328548+00:00
-- url     : https://prove2.me/theorems/6e4340b9-c945-54d4-af90-ae7ec0aca910
-- title:
--   Products $\prod_{b_1\in\nu}\Gamma_x^{(a_2)}(b_1)$ over relations commuting with all excitations commute with the code switching
-- statement:
--   For valid CSS coupled-layer data: if $\nu\in\mathbb F_2^{(B_1)}$ is such that the product $\prod_{b_1\in\nu}b_1$ of Z-stabilizers commutes with every X-excitation $e_x$, then for every layer $a_2$ the product $\prod_{b_1\in\nu}\Gamma_x^{(a_2)}(b_1)$ commutes with the code switching (and therefore remains in the code-switched group); similarly, for the reflected diagram, if $\prod_{a_1\in\mu}a_1$ commutes with every Z-excitation $e_z$, then $\prod_{a_1\in\mu}\Gamma_z^{(b_2)}(a_1)$ commutes with the code switching and remains. These are the operators labelled $M_x\otimes A_2$ and $M_z\otimes B_2$ in Fig. 8.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - reading: CSS codes over arbitrary bases, products such as ∏_{b₂∋q₂} over the stabilizers containing a qubit → CSSCode records δᵀ(q), dᵀ(q) as finite sets (IsValid: they are the transposes), i.e. every qubit lies in finitely many stabilizers; reason: the products in ξ, ζ (p. 8) are only Pauli operators when finite; every finite code is included, and no finiteness of the bases is assumed
--   - reading: "also commutes with the code switching" (the analogue of a metacheck in the tensor product) → commutes with every α, β and lies in codeSwitch S0 {α, β}; reason: the product is an element of S0 (a product of its generators Γ_x^{(a₂)}(b₁)), so commuting with the switching terms is exactly remaining in S; the reflected case is the paper's "Similarly for the reflected diagram"
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Metacheck analogue (Sec. III A), p. 9

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS

namespace CoupledLayerCodes

/-- **Metacheck analogue** (arXiv:2608.10069v1, Sec. III A, p. 9).
If `ν ∈ 𝔽₂^{(B₁)}` is such that the product `∏_{b₁ ∈ ν} b₁` of Z-stabilizers commutes with every
X-excitation `e_x`, then in each layer `a₂` the product `∏_{b₁ ∈ ν} Γ_x^{(a₂)}(b₁)` also commutes with
the code switching (and therefore remains in the switched group); similarly for the reflected
diagram: if `∏_{a₁ ∈ μ} a₁` commutes with every Z-excitation `e_z`, then `∏_{a₁ ∈ μ} Γ_z^{(b₂)}(a₁)`
commutes with the code switching. These are the operators labelled `M_x ⊗ A₂` and `M_z ⊗ B₂` in
Fig. 8. -/
theorem css_metacheck_analogue {A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz : Type*}
    (D : CSSCLData A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz) (hD : D.IsValid) :
    (∀ ν : B1 →₀ ZMod 2, (∀ e, symp (Zop (lin D.C1.d ν)) (Xop (D.KX.ε e)) = 0) →
      ∀ a2, (∀ P ∈ D.switchSet, symp (D.layX a2 (Zop (lin D.KX.d' ν))) P = 0) ∧
        D.layX a2 (Zop (lin D.KX.d' ν)) ∈ codeSwitch D.S0 D.switchSet) ∧
    (∀ μ : A1 →₀ ZMod 2, (∀ e, symp (Xop (lin D.C1.δ μ)) (Zop (D.KZ.ε e)) = 0) →
      ∀ b2, (∀ P ∈ D.switchSet, symp (D.layZ b2 (Xop (lin D.KZ.δ' μ))) P = 0) ∧
        D.layZ b2 (Xop (lin D.KZ.δ' μ)) ∈ codeSwitch D.S0 D.switchSet) := by sorry

end CoupledLayerCodes
