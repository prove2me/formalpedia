-- Prove2me | Theorems.hex_a8.hex_49.Thm_CoupledLayerCodes_double_em_balanced
-- name    : CoupledLayerCodes.double_em_balanced
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:42.917977+00:00
-- url     : https://prove2.me/theorems/a849b333-3761-5929-8609-843f00f9b6cb
-- title:
--   $\omega(\mathrm{CSS}_1)\otimes_G\omega(\mathrm{CSS}_2)=\omega(\mathrm{CSS}_1\boxtimes_{e-m}\mathrm{CSS}_2)\oplus\omega(\mathrm{CSS}_1^\vee\boxtimes_{e-m}\mathrm{CSS}_2)$
-- statement:
--   Let $\mathrm{CSS}_1$, $\mathrm{CSS}_2$ be CSS codes with a right and a left e − m symmetry by $G$ (free actions, $U_g=h^{\gamma(g)}$) and representatives of $\mathrm{CSS}_2$. Then $\omega(\mathrm{CSS})=\mathrm{CSS}\oplus\mathrm{CSS}^\vee$ (B3) for both codes, and the balanced product of the symplectic doubles over the induced pure-permutation actions satisfies
--   $$\omega(\mathrm{CSS}_1)\otimes_G\omega(\mathrm{CSS}_2)=\omega(\mathrm{CSS}_1\boxtimes_{e-m}\mathrm{CSS}_2)\oplus\omega(\mathrm{CSS}_1^\vee\boxtimes_{e-m}\mathrm{CSS}_2),$$
--   where $=$ is an isomorphism of codes (bijections of the qubits and of the stabilizers carrying each stabilizer to the corresponding one), the quotients using the representatives induced by those of $\mathrm{CSS}_2$. (The paper obtains this from the chain isomorphism $\phi:(\mathrm{CSS}_1\otimes\mathrm{CSS}_2)\oplus(\mathrm{CSS}_1^\vee\otimes\mathrm{CSS}_2^\vee)\to\omega(\mathrm{CSS}_1\otimes\mathrm{CSS}_2)$ commuting with the $G$-action and from (B1).)
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - encoding: CSS codes A → Q → B with their X- and Z-stabilizers, tensor products, duals and doubles of chain complexes → CellCx C: one type of cells with degree −1 (X-stabilizer), 0 (qubit), +1 (Z-stabilizer), coboundary cob and boundary bd; tensor product on C₁ × C₂ (degree ±2 cells are not part of the code); reason: a based three-term complex is the same data; one cell type lets an e − m action exchange X- and Z-stabilizers
--   - reading: "=" between CSS codes; ω(CSS) = CSS ⊕ CSS^∨ → an isomorphism of codes: bijections of the representative qubits and of the representative stabilizers with Q-stabilizers carried to stabilizers (CodeIso); for (B3) a degree-preserving bijection of cells intertwining coboundary and boundary; reason: the paper's equalities are isomorphisms of based complexes / codes
--   - reading: the balanced product ⊗_G of the doubles (over the induced pure-permutation action, free) → the quotient (Eq. (10)) of the tensor product of the doubles with trivial onsite unitary, using the induced representatives; reason: for a free pure-permutation action the quotient is the balanced product of [5]
--   - reading: the intermediate statements (ϕ is a chain isomorphism commuting with the G-action, ((CSS₁⊗CSS₂) ⊕ (CSS₁^∨⊗CSS₂^∨))/G = ω(CSS₁ ⊠_{e−m} CSS₂)) → only (B3) and the final isomorphism are stated; reason: they are steps of the proof; the final isomorphism is the result
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Symplectic double of the e − m balanced product (Appendix B.2), p. 37

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells

namespace CoupledLayerCodes

/-- **Symplectic double of the e − m balanced product** (arXiv:2608.10069v1, Appendix B.2,
pp. 34–37). For CSS codes `CSS₁`, `CSS₂` with e − m symmetries by `G` (free actions,
`U_g = h^{γ(g)}`): `ω(CSS) = CSS ⊕ CSS^∨` (B3), and the balanced product (over the induced pure
permutation actions) of the symplectic doubles is
`ω(CSS₁) ⊗_G ω(CSS₂) = ω(CSS₁ ⊠_{e−m} CSS₂) ⊕ ω(CSS₁^∨ ⊠_{e−m} CSS₂)`,
`=` meaning an isomorphism of stabilizer codes (bijections of the qubits and of the stabilizers
carrying each stabilizer to the corresponding one); the quotients use the representatives induced
by any representatives `y = g_y · ỹ` of `CSS₂`. -/
theorem double_em_balanced {G C1 C2 : Type*} [Group G] (K1 : CellCx C1) (K2 : CellCx C2)
    (act1 : C1 → G → C1) (act2 : G → C2 → C2) (γ : G →* Multiplicative (ZMod 2))
    (rep2 : C2 → C2) (elt2 : C2 → G)
    (hK1 : K1.IsValid) (hK2 : K2.IsValid) (h1 : IsEmSymR K1 act1 γ) (h2 : IsEmSymL K2 act2 γ)
    (hsec : IsLeftSection act2 rep2 elt2) :
    (∃ φ, CellCx.Iso K1.double (K1.sum K1.dual) φ) ∧
    (∃ φ, CellCx.Iso K2.double (K2.sum K2.dual) φ) ∧
    CodeIso
      (repQubits (K1.double.tensor K2.double)
          (prodRep (dblAct act1 γ) (dblRepL rep2 elt2 γ) (fun p => elt2 p.1)))
        (quotFamily idCliff (prodRep (dblAct act1 γ) (dblRepL rep2 elt2 γ) (fun p => elt2 p.1))
          (prodElt (fun p => elt2 p.1)) (K1.double.tensor K2.double))
      (sumSet (dblSet (repQubits (K1.tensor K2) (prodRep act1 rep2 elt2)))
        (dblSet (repQubits (K1.dual.tensor K2) (prodRep act1 rep2 elt2))))
      (sumFamily
        (doubledFamily (quotFamily (emCliff γ) (prodRep act1 rep2 elt2) (prodElt elt2)
          (K1.tensor K2)))
        (doubledFamily (quotFamily (emCliff γ) (prodRep act1 rep2 elt2) (prodElt elt2)
          (K1.dual.tensor K2)))) := by sorry

end CoupledLayerCodes
