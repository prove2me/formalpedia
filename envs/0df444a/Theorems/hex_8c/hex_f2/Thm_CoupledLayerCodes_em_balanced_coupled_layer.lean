-- Prove2me | Theorems.hex_8c.hex_f2.Thm_CoupledLayerCodes_em_balanced_coupled_layer
-- name    : CoupledLayerCodes.em_balanced_coupled_layer
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:30.442317+00:00
-- url     : https://prove2.me/theorems/8cf22a1f-d7a6-5967-8061-84f48b3c9053
-- title:
--   The coupled-layer construction yields the e − m balanced product $\mathrm{CSS}_1\boxtimes_{e-m}\mathrm{CSS}_2$
-- statement:
--   With e − m symmetric CSS codes as in Sec. VI and representatives $q_2=g_{q_2}\cdot\tilde q_2$ of the qubits and stabilizers of $\mathrm{CSS}_2$ (X-type $\tilde s_a$, Z-type $\tilde s_b$), stacked group $\mathcal S_0=\langle a_1^{(\tilde q_2)},b_1^{(\tilde q_2)},X_{a_1,\tilde s_b},Z_{b_1,\tilde s_a}\rangle$ and code switching
--   $$\alpha(q_1,\tilde s_a)=\prod_{b_1\ni q_1}X_{b_1,\tilde s_a}\prod_{q_2\in\tilde s_a}U^\dagger_{g_{q_2}}X_{q_1\cdot g_{q_2},\tilde q_2}U_{g_{q_2}},\qquad\beta(q_1,\tilde s_b)=\prod_{a_1\ni q_1}Z_{a_1,\tilde s_b}\prod_{q_2\in\tilde s_b}U^\dagger_{g_{q_2}}Z_{q_1\cdot g_{q_2},\tilde q_2}U_{g_{q_2}}:$$
--   1. $\xi(a_1,\tilde q_2)=a_1^{(\tilde q_2)}\prod_{b_2\ni\tilde q_2}U^\dagger_{g_{b_2}}X_{a_1\cdot g_{b_2},\tilde b_2}U_{g_{b_2}}$ and $\zeta(b_1,\tilde q_2)=b_1^{(\tilde q_2)}\prod_{a_2\ni\tilde q_2}U^\dagger_{g_{a_2}}Z_{b_1\cdot g_{a_2},\tilde a_2}U_{g_{a_2}}$ lie in $\mathcal S_0$;
--   2. $\alpha,\beta,\xi,\zeta$ pairwise commute, so $\mathcal S\supseteq\langle\alpha(q_1,\tilde s_a),\beta(q_1,\tilde s_b),\xi(a_1,\tilde q_2),\zeta(b_1,\tilde q_2)\rangle$;
--   3. this is $\mathrm{CSS}_1\boxtimes_{e-m}\mathrm{CSS}_2$ with qubit representatives $q_1\otimes\tilde q_2$, $a_1\otimes\tilde s_b$, $b_1\otimes\tilde s_a$ and stabilizer representatives $q_1\otimes\tilde s_a$, $q_1\otimes\tilde s_b$, $a_1\otimes\tilde q_2$, $b_1\otimes\tilde q_2$: each term equals the corresponding quotient stabilizer (Eq. (10));
--   4. choosing other representatives only relabels qubits and applies $U_g$ on the affected qubits ($T_{r'}=U_gT_rU_g^\dagger$ for $r=r'\cdot g$).
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - encoding: CSS codes A → Q → B with their X- and Z-stabilizers, tensor products, duals and doubles of chain complexes → CellCx C: one type of cells with degree −1 (X-stabilizer), 0 (qubit), +1 (Z-stabilizer), coboundary cob and boundary bd; tensor product on C₁ × C₂ (degree ±2 cells are not part of the code); reason: a based three-term complex is the same data; one cell type lets an e − m action exchange X- and Z-stabilizers
--   - reading: representatives {q̃₂} of G\Q₂ and s̃ of G\(A₂ ⊕ B₂) → one choice of representatives (rep₂, elt₂) on all cells of CSS₂, with y = elt₂(y) · rep₂(y); reason: the paper chooses representatives of qubits and of stabilizers independently; one map on the disjoint union is the same data
--   - reading: "One can see that this is CSS₁ ⊠_{e−m} CSS₂ with qubit representatives …" → generator-wise equality of α, β, ξ, ζ with the quotient stabilizers emBal of the representative cells, for the product representatives (x · g_y, ỹ); reason: the quotient of the tensor product with these representatives is the e − m balanced product by definition
--   - reading: "If we choose a different representative … we only need to relabel qubits … and apply U_g transversally in the layer" → the single-qubit parts T of the quotient for two choices of CSS₂-representatives differ by U_g at related qubits; reason: this is the representative-independence of Sec. V applied to the product action
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Coupled-layer construction of the e − m balanced product (Sec. VI A), p. 18

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells

namespace CoupledLayerCodes

/-- **Coupled-layer construction of the e − m balanced product** (arXiv:2608.10069v1, Sec. VI A,
p. 18). With e − m symmetric CSS codes as in Sec. VI and representatives `q₂ = g_{q₂} · q̃₂` of the
qubits and stabilizers of `CSS₂` (X-type `s̃_a`, Z-type `s̃_b`):
1. `ξ(a₁, q̃₂)` and `ζ(b₁, q̃₂)` lie in `𝒮₀ = ⟨a₁^{(q̃₂)}, b₁^{(q̃₂)}, X_{a₁,s̃_b}, Z_{b₁,s̃_a}⟩`;
2. `α(q₁, s̃_a)`, `β(q₁, s̃_b)`, `ξ(a₁, q̃₂)`, `ζ(b₁, q̃₂)` pairwise commute, so
   `𝒮 ⊇ ⟨α(q₁,s̃_a), β(q₁,s̃_b), ξ(a₁,q̃₂), ζ(b₁,q̃₂)⟩`;
3. these terms are exactly the stabilizers of `CSS₁ ⊠_{e−m} CSS₂` with qubit representatives
   `q₁ ⊗ q̃₂`, `a₁ ⊗ s̃_b`, `b₁ ⊗ s̃_a` and stabilizer representatives `q₁ ⊗ s̃_a`, `q₁ ⊗ s̃_b`,
   `a₁ ⊗ q̃₂`, `b₁ ⊗ q̃₂`;
4. changing the representatives of `CSS₂` only relabels qubits and applies `U_g` on the affected
   qubit (`T_{r'} = U_g T_r U_g†` for `r = r' · g`). -/
theorem em_balanced_coupled_layer {G C1 C2 : Type*} [Group G] (K1 : CellCx C1) (K2 : CellCx C2)
    (act1 : C1 → G → C1) (act2 : G → C2 → C2) (γ : G →* Multiplicative (ZMod 2))
    (rep2 : C2 → C2) (elt2 : C2 → G)
    (hK1 : K1.IsValid) (hK2 : K2.IsValid) (h1 : IsEmSymR K1 act1 γ) (h2 : IsEmSymL K2 act2 γ)
    (hsec : IsLeftSection act2 rep2 elt2) :
    (∀ c1 q2, K2.deg q2 = 0 → rep2 q2 = q2 →
      (K1.deg c1 = -1 → emXi K1 K2 act1 γ rep2 elt2 c1 q2 ∈ emS0 K1 K2 rep2) ∧
      (K1.deg c1 = 1 → emZeta K1 K2 act1 γ rep2 elt2 c1 q2 ∈ emS0 K1 K2 rep2)) ∧
    (∀ P ∈ emSwitchSet K1 K2 act1 γ rep2 elt2 ∪ emKeptSet K1 K2 act1 γ rep2 elt2,
      ∀ P' ∈ emSwitchSet K1 K2 act1 γ rep2 elt2 ∪ emKeptSet K1 K2 act1 γ rep2 elt2,
        symp P P' = 0) ∧
    Submodule.span (ZMod 2)
        (emSwitchSet K1 K2 act1 γ rep2 elt2 ∪ emKeptSet K1 K2 act1 γ rep2 elt2) ≤
      codeSwitch (emS0 K1 K2 rep2) (emSwitchSet K1 K2 act1 γ rep2 elt2) ∧
    IsRightSection (prodAct act1 act2) (prodRep act1 rep2 elt2) (prodElt elt2) ∧
    (∀ q1 s, K1.deg q1 = 0 → rep2 s = s → K2.deg s = -1 →
      emAlpha K1 K2 act1 γ rep2 elt2 q1 s = emBal K1 K2 act1 γ rep2 elt2 (q1, s)) ∧
    (∀ q1 s, K1.deg q1 = 0 → rep2 s = s → K2.deg s = 1 →
      emBeta K1 K2 act1 γ rep2 elt2 q1 s = emBal K1 K2 act1 γ rep2 elt2 (q1, s)) ∧
    (∀ a1 q2, K1.deg a1 = -1 → K2.deg q2 = 0 → rep2 q2 = q2 →
      emXi K1 K2 act1 γ rep2 elt2 a1 q2 = emBal K1 K2 act1 γ rep2 elt2 (a1, q2)) ∧
    (∀ b1 q2, K1.deg b1 = 1 → K2.deg q2 = 0 → rep2 q2 = q2 →
      emZeta K1 K2 act1 γ rep2 elt2 b1 q2 = emBal K1 K2 act1 γ rep2 elt2 (b1, q2)) ∧
    (∀ (rep2' : C2 → C2) (elt2' : C2 → G), IsLeftSection act2 rep2' elt2' →
      ∀ (j r r' : C1 × C2) (g : G), r = prodAct act1 act2 r' g →
        prodRep act1 rep2 elt2 r = r → prodRep act1 rep2' elt2' r' = r' →
        quotT (emCliff γ) (prodRep act1 rep2' elt2') (prodElt elt2') ((K1.tensor K2).stab j) r' =
          (emCliff γ g).symm
            (quotT (emCliff γ) (prodRep act1 rep2 elt2) (prodElt elt2) ((K1.tensor K2).stab j) r)) := by sorry

end CoupledLayerCodes
