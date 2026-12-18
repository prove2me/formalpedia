-- Prove2me | Theorems.hex_cb.hex_e6.Thm_CoupledLayerCodes_em_balanced_well_defined
-- name    : CoupledLayerCodes.em_balanced_well_defined
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:41:48.599949+00:00
-- url     : https://prove2.me/theorems/cbe60680-8028-51d5-84fd-774cbc115bc9
-- title:
--   The induced e − m action permutes the stabilizers of $\mathrm{CSS}_1\otimes\mathrm{CSS}_2$ and the e − m balanced product is well defined
-- statement:
--   Let $\mathrm{CSS}_1$ and $\mathrm{CSS}_2$ be CSS codes with a group $G$ acting freely from the right and from the left, respectively, the onsite part being trivial or the Hadamard $h$ ($U_g=h^{\gamma(g)}$, the same for both), defining a right and a left e − m symmetry. Then the induced action $(x\otimes y)\cdot g=x\cdot g\otimes g^{-1}\cdot y$ on $\mathrm{CSS}_1\otimes\mathrm{CSS}_2$ is a free right action that permutes the stabilizers — e.g. $\alpha(q_1,a_2)\cdot g=\alpha(q_1\cdot g,g^{-1}\cdot a_2)$ if $U_g=\mathrm{id}$ and $\beta(q_1\cdot g,g^{-1}\cdot a_2)$ if $U_g=h$ — exchanging X- and Z-stabilizers exactly when $U_g=h$; and qubits checked by a single stabilizer of the tensor product all belong to different orbits. As a result the quotient of the stabilizers, the e − m balanced product $\mathrm{CSS}_1\boxtimes_{e-m}\mathrm{CSS}_2$, is well defined.
--
--   Differences from the source:
--   - encoding: Pauli operators and stabilizer groups, up to phase and ordering → finitely supported maps to 𝔽₂² (Pauli Ω) and 𝔽₂-spans; commutation ⟺ symplectic form symp = 0; products of operators are sums; reason: the paper declares phases and orderings irrelevant for commutation (pp. 17, 25); no instance changes
--   - encoding: CSS codes A → Q → B with their X- and Z-stabilizers, tensor products, duals and doubles of chain complexes → CellCx C: one type of cells with degree −1 (X-stabilizer), 0 (qubit), +1 (Z-stabilizer), coboundary cob and boundary bd; tensor product on C₁ × C₂ (degree ±2 cells are not part of the code); reason: a based three-term complex is the same data; one cell type lets an e − m action exchange X- and Z-stabilizers
--   - reading: "a group G acting freely from the right and left respectively" → free on all cells (qubits and stabilizers) of each code; reason: an action on a code permutes qubits and stabilizers; freeness on the stabilizers is part of "acting freely" on the code
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, e − m balanced product is well defined (Sec. VI), p. 18

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells

namespace CoupledLayerCodes

/-- **The e − m balanced product is well defined** (arXiv:2608.10069v1, Sec. VI, p. 18).
Let `CSS₁` and `CSS₂` carry a right and a left e − m symmetry by the same group `G` acting freely,
with onsite unitary `U_g = h^{γ(g)}` (trivial or Hadamard). Then the induced action
`(x ⊗ y) · g = x · g ⊗ g⁻¹ · y` on `CSS₁ ⊗ CSS₂` is a free right action that permutes the stabilizers
(e.g. `α(q₁, a₂) · g = α(q₁ · g, g⁻¹ · a₂)` if `U_g = id` and `β(q₁ · g, g⁻¹ · a₂)` if `U_g = h`),
exchanging X- and Z-stabilizers exactly when `U_g = h`; and the qubits checked by a single
stabilizer of the tensor product all belong to different orbits. Hence the e − m quotient of the
stabilizers, `CSS₁ ⊠_{e−m} CSS₂`, is well defined. -/
theorem em_balanced_well_defined {G C1 C2 : Type*} [Group G] (K1 : CellCx C1) (K2 : CellCx C2)
    (act1 : C1 → G → C1) (act2 : G → C2 → C2) (γ : G →* Multiplicative (ZMod 2))
    (hK1 : K1.IsValid) (hK2 : K2.IsValid) (h1 : IsEmSymR K1 act1 γ) (h2 : IsEmSymL K2 act2 γ) :
    IsRightAction (prodAct act1 act2) ∧ IsFreeRight (prodAct act1 act2) ∧
    (∀ j g, (K1.tensor K2).deg (prodAct act1 act2 j g) =
      if gpar γ g = 0 then (K1.tensor K2).deg j else -(K1.tensor K2).deg j) ∧
    (∀ j g, (K1.tensor K2).stab (prodAct act1 act2 j g) =
      actR (prodAct act1 act2) (emCliff γ) g ((K1.tensor K2).stab j)) ∧
    ∀ j p p', p ∈ ((K1.tensor K2).stab j).support → p' ∈ ((K1.tensor K2).stab j).support →
      (∃ g, p' = prodAct act1 act2 p g) → p = p' := by sorry

end CoupledLayerCodes
