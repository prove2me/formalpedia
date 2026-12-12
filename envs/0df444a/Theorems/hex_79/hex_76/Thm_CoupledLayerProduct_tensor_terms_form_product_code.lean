-- Prove2me | Theorems.hex_79.hex_76.Thm_CoupledLayerProduct_tensor_terms_form_product_code
-- name    : CoupledLayerProduct.tensor_terms_form_product_code
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:48:39.696249+00:00
-- url     : https://prove2.me/theorems/7976f48f-f74d-54a5-8bad-21dfddd4068f
-- title:
--   Coupled-layer terms $\alpha,\beta,\xi,\zeta$ form exactly the checks of $\mathrm{CSS}_1\otimes\mathrm{CSS}_2$ (corrected: Eq. (1) ⊕→⊗ and $b_1^{(q_2)}$ index typos)
-- statement:
--   Let $\mathrm{CSS}_1=(A_1\to Q_1\to B_1)$ and $\mathrm{CSS}_2=(A_2\to Q_2\to B_2)$ be arbitrary finite CSS codes (classical codes included), and let $\mathcal S_0$, $\alpha,\beta,\xi,\zeta$ be the stacked system and the coupled-layer terms on the qubits $(A_1\times B_2)\sqcup(Q_1\times Q_2)\sqcup(B_1\times A_2)$. Then:
--
--   1. all operators $\alpha(q_1,a_2)$ and $\beta(q_1,b_2)$ pairwise commute, so they can be measured simultaneously;
--   2. every $\xi(a_1,q_2)$ and every $\zeta(b_1,q_2)$ belongs to $\mathcal S_0$ and commutes with every $\alpha$ and every $\beta$;
--   3. the four families are exactly the checks of the tensor product code:
--   $$\alpha(q_1,a_2)=X\big(\delta^{-1}_{C\otimes D}(q_1\otimes a_2)\big),\quad \xi(a_1,q_2)=X\big(\delta^{-1}_{C\otimes D}(a_1\otimes q_2)\big),$$
--   $$\beta(q_1,b_2)=Z\big((\delta^{0}_{C\otimes D})^{T}(q_1\otimes b_2)\big),\quad \zeta(b_1,q_2)=Z\big((\delta^{0}_{C\otimes D})^{T}(b_1\otimes q_2)\big),$$
--   so $\langle\alpha,\xi\rangle$ is the X-stabilizer space and $\langle\beta,\zeta\rangle$ the Z-stabilizer space of $\mathrm{CSS}_1\otimes\mathrm{CSS}_2$.
--
--   This identifies the operators produced by condensing excitations in a stack of copies of $\mathrm{CSS}_1$, in the pattern of the checks of $\mathrm{CSS}_2$, with the algebraic tensor product code.
--
--   Differences from the source:
--   - reading: "One can check that these terms commute"; "the following terms in S0 remain" → every pair of measured operators α, β has vanishing symplectic form; every ξ, ζ lies in S0 and commutes with every α and β; reason: the text asserts these facts without formula; this is their literal content
--   - reading: "the four terms form exactly the tensor product code CSS1⊗CSS2" → α(q1,a2) = X(δ^{-1}_{C⊗D}(q1⊗a2)), ξ(a1,q2) = X(δ^{-1}_{C⊗D}(a1⊗q2)), β(q1,b2) = Z((δ^0_{C⊗D})^T(q1⊗b2)), ζ(b1,q2) = Z((δ^0_{C⊗D})^T(b1⊗q2)), hence span{α, ξ} and span{β, ζ} are the X- and Z-stabilizer spaces of CSS1 ⊗ CSS2; reason: generator-wise identity with the checks of the product complex (Definition 7, SM p. 3, PDF 8); the stronger reading that the code-switched group equals ⟨α, β, ξ, ζ⟩ is false when CSS1 has metachecks not absorbed by the product (2D Ising ⊗ repetition code, PDF 29; PDF 4 'Subtleties with metachecks'), and the exact group is the mission's goal
--   - correction: Eq. (1) prints the check spaces as (A1⊗Q2)⊕(Q1⊕A2) and (B1⊗Q2)⊕(Q1⊕B2); the layer stabilizer is printed b1^(q2) = ∏_{q1∈b2} Z_{q1,q2} → X-checks (A1×Q2) ⊕ (Q1×A2), Z-checks (B1×Q2) ⊕ (Q1×B2); b1^(q2) = ∏_{q1∈b1} Z_{q1,q2}; reason: typos: Fig. 1 (PDF 2), Fig. 3 (PDF 3) and Definition 7 (PDF 8) have Q1⊗A2 and Q1⊗B2, and b2 is not a set of Q1-qubits; nothing is excluded
--   - encoding: stabilizer groups and products of Pauli operators, with phases and signs not tracked → Pauli operators modulo phase as pairs (x, z) of F2-vectors, product = sum, groups = F2-subspaces, generated group = span, commutation = vanishing symplectic form; reason: the paper never tracks phases or measurement signs; same objects
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Construction of Quantum Product Codes, arXiv:2603.08711v2, Main result (main text, PDF 2-3), PDF p. 2-3 (Eq. (1) p. 1; Definition 7, SM p. 3, PDF 8)

import Mathlib
import Definitions.hex_bd.hex_90.Def_CoupledLayerProduct_Basic
import Definitions.hex_6d.hex_54.Def_CoupledLayerProduct_Tensor

namespace CoupledLayerProduct

/-- **The coupled-layer terms form exactly the tensor product code**
(arXiv:2603.08711v2, main text pp. 2–3, PDF 2–3).

For any two finite CSS codes `CSS1`, `CSS2`:
1. the measured operators `α(q1, a2)`, `β(q1, b2)` pairwise commute;
2. every `ξ(a1, q2)` and every `ζ(b1, q2)` lies in the stacked group `S0` and commutes with every
   `α` and every `β`;
3. `α(q1, a2) = δ^{-1}_{C⊗D}(q1 ⊗ a2)`, `ξ(a1, q2) = δ^{-1}_{C⊗D}(a1 ⊗ q2)` as X-operators and
   `β(q1, b2) = (δ^0_{C⊗D})ᵀ(q1 ⊗ b2)`, `ζ(b1, q2) = (δ^0_{C⊗D})ᵀ(b1 ⊗ q2)` as Z-operators, so
   `span{α, ξ}` is the X-stabilizer space and `span{β, ζ}` the Z-stabilizer space of
   `CSS1 ⊗ CSS2`. -/
theorem tensor_terms_form_product_code
    {A1 Q1 B1 A2 Q2 B2 : Type*}
    [Fintype A1] [Fintype Q1] [Fintype B1] [Fintype A2] [Fintype Q2] [Fintype B2]
    [DecidableEq A1] [DecidableEq Q1] [DecidableEq B1]
    [DecidableEq A2] [DecidableEq Q2] [DecidableEq B2]
    (C1 : CSSCode A1 Q1 B1) (C2 : CSSCode A2 Q2 B2) :
    -- (i) the code-switching terms commute
    (∀ P ∈ couplingSet C1 C2, ∀ P' ∈ couplingSet C1 C2, symp P P' = 0) ∧
    -- (ii) ξ and ζ belong to S0 and commute with every α and β
    (∀ P ∈ Set.range (fun p : A1 × Q2 => xi C1 C2 p.1 p.2) ∪
        Set.range (fun p : B1 × Q2 => zeta C1 C2 p.1 p.2),
      P ∈ S0 C1 C2 ∧ ∀ P' ∈ couplingSet C1 C2, symp P P' = 0) ∧
    -- (iii) generator-wise identification with the checks of CSS1 ⊗ CSS2
    (∀ q1 a2, alpha C1 C2 q1 a2 = Xop (tensorXCheck C1 C2 (Sum.inr (q1, a2)))) ∧
    (∀ a1 q2, xi C1 C2 a1 q2 = Xop (tensorXCheck C1 C2 (Sum.inl (a1, q2)))) ∧
    (∀ q1 b2, beta C1 C2 q1 b2 = Zop (tensorZCheck C1 C2 (Sum.inr (q1, b2)))) ∧
    (∀ b1 q2, zeta C1 C2 b1 q2 = Zop (tensorZCheck C1 C2 (Sum.inl (b1, q2)))) ∧
    Submodule.span (ZMod 2)
        (Set.range (fun p : Q1 × A2 => alpha C1 C2 p.1 p.2) ∪
         Set.range (fun p : A1 × Q2 => xi C1 C2 p.1 p.2)) = tensorXStab C1 C2 ∧
    Submodule.span (ZMod 2)
        (Set.range (fun p : Q1 × B2 => beta C1 C2 p.1 p.2) ∪
         Set.range (fun p : B1 × Q2 => zeta C1 C2 p.1 p.2)) = tensorZStab C1 C2 := by sorry

end CoupledLayerProduct
