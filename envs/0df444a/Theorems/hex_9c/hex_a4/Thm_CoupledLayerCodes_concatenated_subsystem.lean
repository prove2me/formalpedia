-- Prove2me | Theorems.hex_9c.hex_a4.Thm_CoupledLayerCodes_concatenated_subsystem
-- name    : CoupledLayerCodes.concatenated_subsystem
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:40:14.417616+00:00
-- url     : https://prove2.me/theorems/9ca4b908-6708-51f3-999f-c43d01452dd7
-- title:
--   Concatenated and subsystem coupled-layer codes: ancilla cancellation and gauge fixing to $\mathcal S_{\mathrm{concat}}$
-- statement:
--   For valid CSS coupled-layer data:
--   1. for $\mu\in\mathrm{Ker}\,\epsilon'_x$, $\prod_{e_x\in\mu}\alpha(e_x,a_2)=\prod_{q_2\in a_2}\mathcal X(\epsilon_x(\mu))^{(q_2)}$, and for $\nu\in\mathrm{Ker}\,\epsilon'_z$, $\prod_{e_z\in\nu}\beta(e_z,b_2)=\prod_{q_2\in b_2}\mathcal Z(\epsilon_z(\nu))^{(q_2)}$, by cancelling ancillas (so with $\epsilon_x(\mathrm{Ker}\,\epsilon'_x)=L_X$, $\epsilon_z(\mathrm{Ker}\,\epsilon'_z)=L_Z$ the large stabilizers of $\mathcal S_{\mathrm{concat}}$ are products of code-switching terms);
--   2. gauge fixing the subsystem code $\mathcal G=\langle i,a_1^{(q_2)},b_1^{(q_2)},e_x^{(a_2)},e_z^{(b_2)}\rangle$ — adding $a_1^{(q_2)}$, $b_1^{(q_2)}$ and keeping only the elements of $\mathcal G$ that commute with them — gives, modulo $i$,
--   $$\big\langle a_1^{(q_2)},b_1^{(q_2)},\textstyle\prod_{e_x\in\mu}e_x^{(a_2)},\prod_{e_z\in\nu}e_z^{(b_2)}\ \big|\ \mu\in\epsilon_x^{-1}(\mathrm{Ker}\,d_1^T),\ \nu\in\epsilon_z^{-1}(\mathrm{Ker}\,\delta_1^T)\big\rangle;$$
--   3. if $\epsilon_x^{-1}(\mathrm{Ker}\,d_1^T)=\mathrm{Ker}\,\epsilon'_x$ and $\epsilon_z^{-1}(\mathrm{Ker}\,\delta_1^T)=\mathrm{Ker}\,\epsilon'_z$, this is precisely $\mathcal S_{\mathrm{concat}}$ for $L_X=\epsilon_x(\mathrm{Ker}\,\epsilon'_x)$, $L_Z=\epsilon_z(\mathrm{Ker}\,\epsilon'_z)$.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - reading: CSS codes over arbitrary bases, products such as ∏_{b₂∋q₂} over the stabilizers containing a qubit → CSSCode records δᵀ(q), dᵀ(q) as finite sets (IsValid: they are the transposes), i.e. every qubit lies in finitely many stabilizers; reason: the products in ξ, ζ (p. 8) are only Pauli operators when finite; every finite code is included, and no finiteness of the bases is assumed
--   - reading: gauge group "⟨i, …⟩" and "the stabilizer group (modulo i)"; "we keep add operators a₁^{(q₂)} and b₁^{(q₂)}, and remove all operators in 𝒢 that do not commute" → phases dropped; gauge fixing = codeSwitch 𝒢 {a₁^{(q₂)}, b₁^{(q₂)}} (the added operators together with the elements of 𝒢 commuting with all of them); reason: modulo phase the generator i is trivial; this is the operational description on p. 10
--   - reading: "If the cones satisfy ε_x(Ker ε′_x) = L_X …, products of α … are exactly ∏ X(μ)^{(q₂)}" → the product identity is stated for every μ ∈ Ker ε′_x (and ν ∈ Ker ε′_z), which covers all μ with ε_x(μ) ∈ L_X; reason: L_X is by definition the image ε_x(Ker ε′_x)
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Concatenated and subsystem coupled-layer codes (Sec. III B), p. 10

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS

namespace CoupledLayerCodes

/-- **Concatenated and subsystem coupled-layer codes** (arXiv:2608.10069v1, Sec. III B, pp. 9–10).
For valid CSS coupled-layer data:
1. for `μ ∈ Ker ε'_x` the product `∏_{e_x ∈ μ} α(e_x, a₂)` equals `∏_{q₂ ∈ a₂} 𝒳(ε_x(μ))^{(q₂)}` (the
   ancillas cancel), and for `ν ∈ Ker ε'_z`, `∏_{e_z ∈ ν} β(e_z, b₂) = ∏_{q₂ ∈ b₂} 𝒵(ε_z(ν))^{(q₂)}`; so
   with `L_X = ε_x(Ker ε'_x)`, `L_Z = ε_z(Ker ε'_z)` the large stabilizers of `𝒮_concat` lie in the
   CSS coupled-layer code;
2. gauge fixing the subsystem code `𝒢 = ⟨i, a₁^{(q₂)}, b₁^{(q₂)}, e_x^{(a₂)}, e_z^{(b₂)}⟩` — adding
   `a₁^{(q₂)}, b₁^{(q₂)}` and keeping the elements of `𝒢` commuting with them — gives
   `⟨a₁^{(q₂)}, b₁^{(q₂)}, ∏_{e_x ∈ μ} e_x^{(a₂)}, ∏_{e_z ∈ ν} e_z^{(b₂)} | μ ∈ ε_x^{-1}(Ker d₁ᵀ),
   ν ∈ ε_z^{-1}(Ker δ₁ᵀ)⟩` (modulo `i`);
3. if `ε_x^{-1}(Ker d₁ᵀ) = Ker ε'_x` and `ε_z^{-1}(Ker δ₁ᵀ) = Ker ε'_z`, this is precisely `𝒮_concat`
   for `L_X = ε_x(Ker ε'_x)` and `L_Z = ε_z(Ker ε'_z)`. -/
theorem concatenated_subsystem {A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz : Type*}
    (D : CSSCLData A1 Q1 B1 A2 Q2 B2 Ex Qx Ez Qz) (hD : D.IsValid) :
    (∀ μ ∈ LinearMap.ker (lin D.KX.ε'), ∀ a2,
      μ.sum (fun e c => c • D.α e a2) =
        ∑ q2 ∈ (D.C2.δ a2).support, D.lay1 q2 (Xop (lin D.KX.ε μ))) ∧
    (∀ ν ∈ LinearMap.ker (lin D.KZ.ε'), ∀ b2,
      ν.sum (fun e c => c • D.β e b2) =
        ∑ q2 ∈ (D.C2.d b2).support, D.lay1 q2 (Zop (lin D.KZ.ε ν))) ∧
    codeSwitch D.gaugeGroup D.layerStabs = D.gaugeFixedGroup ∧
    (Submodule.comap (lin D.KX.ε) (perp D.C1.d) = LinearMap.ker (lin D.KX.ε') →
      Submodule.comap (lin D.KZ.ε) (perp D.C1.δ) = LinearMap.ker (lin D.KZ.ε') →
      D.gaugeFixedGroup =
        D.Sconcat (Submodule.map (lin D.KX.ε) (LinearMap.ker (lin D.KX.ε')))
          (Submodule.map (lin D.KZ.ε) (LinearMap.ker (lin D.KZ.ε')))) := by sorry

end CoupledLayerCodes
