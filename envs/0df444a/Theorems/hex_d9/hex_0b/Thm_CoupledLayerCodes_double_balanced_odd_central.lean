-- Prove2me | Theorems.hex_d9.hex_0b.Thm_CoupledLayerCodes_double_balanced_odd_central
-- name    : CoupledLayerCodes.double_balanced_odd_central
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:52.333757+00:00
-- url     : https://prove2.me/theorems/d90b6538-6fb3-5e7a-abad-3bc4565e3483
-- title:
--   With a central $g$ with $\gamma(g)=1$: $\omega(\mathrm{CSS}_1)\otimes_G\omega(\mathrm{CSS}_2)\cong\omega^2(\mathrm{CSS}_1\boxtimes_{e-m}\mathrm{CSS}_2)$
-- statement:
--   In the setting of Appendix B.2, suppose some $g\in G$ has $\gamma(g)=1$ ($U_g=h$). Then $x\mapsto x\cdot g$ ($x\in A_1,B_1,Q_1$) is an isomorphism $\mathrm{CSS}_1\to\mathrm{CSS}_1^\vee$, and $x_1\otimes x_2\mapsto x_1\cdot g\otimes x_2$ is an isomorphism $\mathrm{CSS}_1\otimes\mathrm{CSS}_2\to\mathrm{CSS}_1^\vee\otimes\mathrm{CSS}_2$. If moreover $g\in Z(G)$, this map commutes with the $G$-action and
--   $$\omega(\mathrm{CSS}_1)\otimes_G\omega(\mathrm{CSS}_2)\cong\omega^2(\mathrm{CSS}_1\boxtimes_{e-m}\mathrm{CSS}_2)$$
--   (two copies). In particular this holds when $G$ is abelian with some $g$ such that $\gamma(g)=1$.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - encoding: CSS codes A → Q → B with their X- and Z-stabilizers, tensor products, duals and doubles of chain complexes → CellCx C: one type of cells with degree −1 (X-stabilizer), 0 (qubit), +1 (Z-stabilizer), coboundary cob and boundary bd; tensor product on C₁ × C₂ (degree ±2 cells are not part of the code); reason: a based three-term complex is the same data; one cell type lets an e − m action exchange X- and Z-stabilizers
--   - reading: "ω²(CSS₁ ⊠_{e−m} CSS₂)"; "≅"; "extends to a G-module isomorphism" → the direct sum of two copies of ω(CSS₁ ⊠_{e−m} CSS₂); a code isomorphism (CodeIso); the map commutes with the induced action; reason: as in the previous milestone
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Doubled balanced product with an odd central element (Appendix B.2), p. 37

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells

namespace CoupledLayerCodes

/-- **Doubled balanced product with an odd central element** (arXiv:2608.10069v1, Appendix B.2,
p. 37). In the setting of Appendix B.2, if some `g₀ ∈ G` has `γ(g₀) = 1` (`U_{g₀} = h`), then
`x ↦ x · g₀` is an isomorphism `CSS₁ → CSS₁^∨` and `x₁ ⊗ x₂ ↦ x₁ · g₀ ⊗ x₂` an isomorphism
`CSS₁ ⊗ CSS₂ → CSS₁^∨ ⊗ CSS₂`; if moreover `g₀ ∈ Z(G)` this map commutes with the `G`-action and
`ω(CSS₁) ⊗_G ω(CSS₂) ≅ ω²(CSS₁ ⊠_{e−m} CSS₂)` (two copies). In particular this holds when `G` is
abelian with some `g₀` such that `γ(g₀) = 1`. -/
theorem double_balanced_odd_central {G C1 C2 : Type*} [Group G] (K1 : CellCx C1)
    (K2 : CellCx C2) (act1 : C1 → G → C1) (act2 : G → C2 → C2) (γ : G →* Multiplicative (ZMod 2))
    (rep2 : C2 → C2) (elt2 : C2 → G)
    (hK1 : K1.IsValid) (hK2 : K2.IsValid) (h1 : IsEmSymR K1 act1 γ) (h2 : IsEmSymL K2 act2 γ)
    (hsec : IsLeftSection act2 rep2 elt2) (g0 : G) (hg0 : gpar γ g0 = 1) :
    (∃ φ : C1 ≃ C1, (∀ x, φ x = act1 x g0) ∧ CellCx.Iso K1 K1.dual φ) ∧
    (∃ φ : C1 × C2 ≃ C1 × C2, (∀ p, φ p = (act1 p.1 g0, p.2)) ∧
      CellCx.Iso (K1.tensor K2) (K1.dual.tensor K2) φ) ∧
    (g0 ∈ Subgroup.center G →
      (∀ p g, prodAct act1 act2 (act1 p.1 g0, p.2) g =
        (act1 (prodAct act1 act2 p g).1 g0, (prodAct act1 act2 p g).2)) ∧
      CodeIso
        (repQubits (K1.double.tensor K2.double)
          (prodRep (dblAct act1 γ) (dblRepL rep2 elt2 γ) (fun p => elt2 p.1)))
        (quotFamily idCliff (prodRep (dblAct act1 γ) (dblRepL rep2 elt2 γ) (fun p => elt2 p.1))
          (prodElt (fun p => elt2 p.1)) (K1.double.tensor K2.double))
        (sumSet (dblSet (repQubits (K1.tensor K2) (prodRep act1 rep2 elt2)))
          (dblSet (repQubits (K1.tensor K2) (prodRep act1 rep2 elt2))))
        (sumFamily
          (doubledFamily (quotFamily (emCliff γ) (prodRep act1 rep2 elt2) (prodElt elt2)
            (K1.tensor K2)))
          (doubledFamily (quotFamily (emCliff γ) (prodRep act1 rep2 elt2) (prodElt elt2)
            (K1.tensor K2))))) ∧
    ((∀ a b : G, a * b = b * a) →
      CodeIso
        (repQubits (K1.double.tensor K2.double)
          (prodRep (dblAct act1 γ) (dblRepL rep2 elt2 γ) (fun p => elt2 p.1)))
        (quotFamily idCliff (prodRep (dblAct act1 γ) (dblRepL rep2 elt2 γ) (fun p => elt2 p.1))
          (prodElt (fun p => elt2 p.1)) (K1.double.tensor K2.double))
        (sumSet (dblSet (repQubits (K1.tensor K2) (prodRep act1 rep2 elt2)))
          (dblSet (repQubits (K1.tensor K2) (prodRep act1 rep2 elt2))))
        (sumFamily
          (doubledFamily (quotFamily (emCliff γ) (prodRep act1 rep2 elt2) (prodElt elt2)
            (K1.tensor K2)))
          (doubledFamily (quotFamily (emCliff γ) (prodRep act1 rep2 elt2) (prodElt elt2)
            (K1.tensor K2))))) := by sorry

end CoupledLayerCodes
