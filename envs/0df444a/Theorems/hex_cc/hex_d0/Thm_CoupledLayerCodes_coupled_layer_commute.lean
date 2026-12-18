-- Prove2me | Theorems.hex_cc.hex_d0.Thm_CoupledLayerCodes_coupled_layer_commute
-- name    : CoupledLayerCodes.coupled_layer_commute
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:28.444391+00:00
-- url     : https://prove2.me/theorems/ccd05f91-912b-5e43-a991-ec98fb79c2ef
-- title:
--   The coupled-layer terms $h(i,\alpha),h(j,\beta),h(k,\gamma),h(t,q)$ pairwise commute
-- statement:
--   For valid coupled-layer data (Sec. IV): the code-switching terms $h(i,\alpha)$, $h(j,\beta)$, $h(k,\gamma)$ pairwise commute; every kept term
--   $$h(t,q)=h_t^{(q)}\prod_{\mathcal X_\alpha\ni q}\Gamma_x^{(\alpha)}(h_t)\prod_{\mathcal Y_\beta\ni q}\Gamma_y^{(\beta)}(h_t)\prod_{\mathcal Z_\gamma\ni q}\Gamma_z^{(\gamma)}(h_t)$$
--   belongs to $\mathcal S_0$; $\mathrm{sgn}(h(t,q),h(i,\alpha))=\mathrm{sgn}(h_t,a_{\alpha,i})\,\mathrm{sgn}(\Gamma_x^{(\alpha)}(h_t),\Gamma_x^{(\alpha)}(a_{\alpha,i}))$ if $q\in\mathcal X_\alpha$ (and $1$ otherwise), which equals $1$ because $\Gamma_x^{(\alpha)}$ preserves commutation (similarly for $\beta$, $\gamma$); hence $\mathcal S\supseteq\langle h(t,q),h(i,\alpha),h(j,\beta),h(k,\gamma)\rangle$, and this group (the coupled-layer code) is a stabilizer group.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - encoding: three families of checks 𝒳_α, 𝒴_β, 𝒵_γ of the second code with their own index sets → one family f_s with a type τ(s) ∈ {X, Y, Z}; reason: a relabelling of the same data
--   - reading: the products ∏_{𝒳_α ∋ q} etc. over the checks containing q → the data record, for each qubit, the finite set of checks containing it (local finiteness of the second code); reason: the products must be finite to be Pauli operators; every finite second code is included
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Coupled-layer code commutation (Sec. IV), p. 14

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_ca.hex_3b.Def_CoupledLayerCodes_CoupledLayer

open Classical

namespace CoupledLayerCodes

/-- **Coupled-layer code commutation** (arXiv:2608.10069v1, Sec. IV, p. 14).
For valid coupled-layer data: the code-switching terms `h(i,α)`, `h(j,β)`, `h(k,γ)` pairwise commute;
every kept term `h(t,q) = h_t^{(q)} ∏_{𝒳_α ∋ q} Γ_x^{(α)}(h_t) ∏_{𝒴_β ∋ q} Γ_y^{(β)}(h_t) ∏_{𝒵_γ ∋ q} Γ_z^{(γ)}(h_t)`
belongs to `𝒮₀`; their commutation sign is
`sgn(h(t,q), h(i,α)) = sgn(h_t, a_{α,i}) sgn(Γ_x^{(α)}(h_t), Γ_x^{(α)}(a_{α,i}))` when `q ∈ 𝒳_α` (and `1`
otherwise), which is `1`; hence `𝒮 ⊇ ⟨h(t,q), h(i,α), h(j,β), h(k,γ)⟩`, and this group (the
coupled-layer code) is a stabilizer group. -/
theorem coupled_layer_commute {Q1 Q2 T S : Type} (D : CLData Q1 Q2 T S) (hD : D.IsValid) :
    (∀ P ∈ D.switchSet, ∀ P' ∈ D.switchSet, symp P P' = 0) ∧
    (∀ t q, D.hKeep t q ∈ D.S0) ∧
    (∀ t q s i, symp (D.hKeep t q) (D.hSwitch s i) =
      if q ∈ (D.f s).support then
        symp (D.h t) (D.e s i) + symp (D.Γ s (Sum.inl t)) (D.Γ s (Sum.inr i))
      else 0) ∧
    (∀ t q, ∀ P ∈ D.switchSet, symp (D.hKeep t q) P = 0) ∧
    D.group ≤ D.switched ∧ IsIsotropic D.group := by sorry

end CoupledLayerCodes
