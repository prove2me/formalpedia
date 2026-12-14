-- Prove2me | Theorems.hex_bf.hex_a7.Thm_CoupledLayerCodes_coupled_layer_reduces_css
-- name    : CoupledLayerCodes.coupled_layer_reduces_css
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:30.459966+00:00
-- url     : https://prove2.me/theorems/bfa702b1-c24d-50d2-98f2-154bf7aaef17
-- title:
--   The coupled-layer code with CSS data is the CSS coupled-layer code
-- statement:
--   Take $\mathcal H=\mathrm{CSS}_1$ with stabilizers $a_1$, $b_1$; no $\mathcal Y_\beta$; $\{\mathcal X_\alpha\}$, $\{\mathcal Z_\gamma\}$ the stabilizers $a_2$, $b_2$ of $\mathrm{CSS}_2$; excitation algebras $\mathcal A_x^{(a_2)}\equiv\mathcal A_x$, $\mathcal A_z^{(b_2)}\equiv\mathcal A_z$ with excitations $\{e_{x,i}\}$, $\{e_{z,k}\}$; and $\Gamma_x^{(a_2)}\equiv\Gamma_x$, $\Gamma_z^{(b_2)}\equiv\Gamma_z$ mapping all $a_1$ (resp. $b_1$) to the identity, so that $(\mathcal A_x,\Gamma_x)$ and $(\mathcal A_z,\Gamma_z)$ are the mapping cones of Figs. 5 and 6. For valid CSS coupled-layer data this is valid coupled-layer data, and under the identification of the qubits $(Q_1\otimes Q_2)\oplus(\bigoplus_{a_2}Q_x)\oplus(\bigoplus_{b_2}Q_z)\cong(Q_1\otimes Q_2)\oplus(Q_x\otimes A_2)\oplus(Q_z\otimes B_2)$:
--   $h(i,a_2)=\alpha(e_{x,i},a_2)$, $h(k,b_2)=\beta(e_{z,k},b_2)$, $h(a_1,q_2)=\xi(a_1,q_2)$, $h(b_1,q_2)=\zeta(b_1,q_2)$; hence the CSS coupled-layer code is recovered.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - reading: CSS codes over arbitrary bases, products such as ∏_{b₂∋q₂} over the stabilizers containing a qubit → CSSCode records δᵀ(q), dᵀ(q) as finite sets (IsValid: they are the transposes), i.e. every qubit lies in finitely many stabilizers; reason: the products in ξ, ζ (p. 8) are only Pauli operators when finite; every finite code is included, and no finiteness of the bases is assumed
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Reduction to the CSS coupled-layer code (Sec. IV), p. 14

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ca.hex_3b.Def_CoupledLayerCodes_CoupledLayer

namespace CoupledLayerCodes

/-- **Reduction to the CSS coupled-layer code** (arXiv:2608.10069v1, Sec. IV, p. 14).
Take `ℋ = CSS₁` (stabilizers `a₁`, `b₁`), no `𝒴_β`, `{𝒳_α} ∪ {𝒵_γ}` the stabilizers `a₂`, `b₂` of
`CSS₂`, the excitation algebras `𝒜_x^{(a₂)} ≡ 𝒜_x`, `𝒜_z^{(b₂)} ≡ 𝒜_z` with excitations `e_{x,i}`, `e_{z,k}`,
and the maps `Γ_x^{(a₂)} ≡ Γ_x`, `Γ_z^{(b₂)} ≡ Γ_z` sending all `a₁` (resp. `b₁`) to the identity (the
mapping cones of Figs. 5–6). Then the data are valid coupled-layer data and, under the
identification of the qubits, `h(i, a₂) = α(e_{x,i}, a₂)`, `h(k, b₂) = β(e_{z,k}, b₂)`,
`h(a₁, q₂) = ξ(a₁, q₂)`, `h(b₁, q₂) = ζ(b₁, q₂)`: the CSS coupled-layer code is recovered. -/
theorem coupled_layer_reduces_css {A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz : Type}
    (D : CSSCLData A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz) (hD : D.IsValid) :
    D.toCL.IsValid ∧ Function.Bijective D.toCLQubit ∧
    (∀ (e : Ex) a2, relabel D.toCLQubit (D.toCL.hSwitch (Sum.inl a2) e) = D.α e a2) ∧
    (∀ (e : Ez) b2, relabel D.toCLQubit (D.toCL.hSwitch (Sum.inr b2) e) = D.β e b2) ∧
    (∀ a1 q2, relabel D.toCLQubit (D.toCL.hKeep (Sum.inl a1) q2) = D.ξ a1 q2) ∧
    (∀ b1 q2, relabel D.toCLQubit (D.toCL.hKeep (Sum.inr b1) q2) = D.ζ b1 q2) ∧
    Submodule.map (relabelL D.toCLQubit) D.toCL.group = D.group := by sorry

end CoupledLayerCodes
