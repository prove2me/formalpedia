-- Prove2me | Theorems.hex_7a.hex_23.Thm_CoupledLayerCodes_coupled_layer_surviving
-- name    : CoupledLayerCodes.coupled_layer_surviving
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:31.742041+00:00
-- url     : https://prove2.me/theorems/7a23adff-b3eb-57c0-8750-8e1c788202b3
-- title:
--   Products $\prod_{t\in T}\Gamma_x^{(\alpha)}(h_t)$ remain in the coupled-layer code
-- statement:
--   For valid coupled-layer data: if a product $\prod_{t\in T}h_t$ (over a finite set $T$ of generators) commutes with $a_{\alpha,i}$ for all $i$ (with $\alpha$ fixed), then $\prod_{t\in T}\Gamma_x^{(\alpha)}(h_t)$ remains in the code-switched group $\mathcal S$; in particular, if there is a relation $\prod_{t\in T}h_t=1$, then $\prod_{t\in T}\Gamma_x^{(\alpha)}(h_t)\in\mathcal S$ for all $\alpha$. The same holds for the checks $\mathcal Y_\beta$, $\mathcal Z_\gamma$.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - encoding: the X-type checks 𝒳_α, with "similarly" for the others → stated for every check s of the second code (types X, Y, Z indexed together); reason: the argument does not use the type
--   - reading: the products ∏_{𝒳_α ∋ q} etc. over the checks containing q → the data record, for each qubit, the finite set of checks containing it (local finiteness of the second code); reason: part of the validity of the coupled-layer data (CLData.IsValid), as in the commutation milestone; finite codes are a special case
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Surviving stabilizer products (Sec. IV), p. 14

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_ca.hex_3b.Def_CoupledLayerCodes_CoupledLayer

namespace CoupledLayerCodes

/-- **Surviving stabilizer products** (arXiv:2608.10069v1, Sec. IV, p. 14).
For valid coupled-layer data: if a product `∏_{t ∈ T} h_t` commutes with `a_{α,i}` for all `i` (with
`α` fixed), then `∏_{t ∈ T} Γ_x^{(α)}(h_t)` remains in `𝒮`; in particular, if `∏_{t ∈ T} h_t = 1` is a
relation between the stabilizers, then `∏_{t ∈ T} Γ_x^{(α)}(h_t) ∈ 𝒮` for all `α`. (Stated for every
check of the second code, of any type X, Y or Z.) -/
theorem coupled_layer_surviving {Q1 Q2 T S : Type} (D : CLData Q1 Q2 T S) (hD : D.IsValid) :
    (∀ (s : S) (Tf : Finset T), (∀ i, symp (∑ t ∈ Tf, D.h t) (D.e s i) = 0) →
      ∑ t ∈ Tf, D.aux s (D.Γ s (Sum.inl t)) ∈ D.switched) ∧
    (∀ Tf : Finset T, ∑ t ∈ Tf, D.h t = 0 →
      ∀ s, ∑ t ∈ Tf, D.aux s (D.Γ s (Sum.inl t)) ∈ D.switched) := by sorry

end CoupledLayerCodes
