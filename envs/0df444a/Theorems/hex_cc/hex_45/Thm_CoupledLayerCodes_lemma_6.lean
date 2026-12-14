-- Prove2me | Theorems.hex_cc.hex_45.Thm_CoupledLayerCodes_lemma_6
-- name    : CoupledLayerCodes.lemma_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:42:54.725721+00:00
-- url     : https://prove2.me/theorems/cc45bfdd-5b9d-55e2-b624-0751e37378b5
-- title:
--   Lemma 6 — overlapping pairs of terms of $A(e,\tilde f)$, $A(e',\tilde f')$ correspond to $\mathcal K$ and have disjoint overlap regions
-- statement:
--   **Lemma 6.** In the setting of Lemma 3, let $e\in\mathcal E^{(\tilde f)}$ and $e'\in\mathcal E^{(\tilde f')}$ be excitations from families of non-identity operators with mutually disjoint supports freely permuted by $G$. The pairs of terms $\mathcal U_{g_{q_2}}(e^{(\tilde q_2)})$ ($q_2\in\tilde f$) of $A(e,\tilde f)$ and $\mathcal U_{g_{q_2'}}(e'^{(\tilde q_2')})$ ($q_2'\in\tilde f'$) of $A(e',\tilde f')$ that have non-empty overlapping supports are in one-to-one correspondence, via $(q_2,q_2')\mapsto(q_2',q_2)$, with the pairs
--   $$\mathcal K:=\{(q_2,g\cdot q_2)\in\tilde f'\times\tilde f\mid\mathrm{Supp}(e')\cap\mathrm{Supp}(\mathcal U_g(e))\ne\emptyset\}.$$
--   Moreover, the overlapping regions between different pairs are mutually disjoint.
--
--   Differences from the source:
--   - reading: 𝒦 := {(q₂, g · q₂) ∈ f̃′ × f̃ | Supp(e′) ∩ Supp(𝒰_g(e)) ≠ ∅} with g implicit → {(q₂, q₂″) ∈ f̃′ × f̃ | ∃ g, q₂″ = g · q₂ ∧ Supp(e′) ∩ Supp(𝒰_g(e)) ≠ ∅} (g is unique by freeness); reason: the printed set leaves g unquantified
--   - reading: "the overlapping regions between each pairs are mutually disjoint" (proved in a fixed layer) → the overlap regions of any two distinct overlapping pairs are disjoint; reason: pairs in different layers have disjoint regions trivially
--   - reading: excitations with "supports … mutually disjoint and freely permuted by G" → IsExcFamily for both families (non-identity operators); reason: as in Lemma 4
--   - generalization: e ∈ ℰ^{(f̃)}, e′ ∈ ℰ^{(f̃′)} of types τ(f̃), τ(f̃′); f̃, f̃′ stabilizer representatives of ℱ → excitation families of any Pauli content; f̃, f̃′ any Pauli operators on Q₂; reason: the lemma uses only supports; the paper's case is a special case
-- source:
--   Zhang, Wei, Tantivasadakarn, Coupled-Layer Codes: Beyond Quantum Product Constructions, arXiv:2608.10069v1, Lemma 6, p. 40

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS
import Definitions.hex_ea.hex_fb.Def_CoupledLayerCodes_Quotient
import Definitions.hex_bb.hex_f4.Def_CoupledLayerCodes_Cells
import Definitions.hex_3c.hex_1e.Def_CoupledLayerCodes_Balanced

open Classical

namespace CoupledLayerCodes

/-- **Lemma 6** (arXiv:2608.10069v1, Appendix C, p. 40). Let `e ∈ ℰ^{(f̃)}` and `e' ∈ ℰ^{(f̃')}` be
excitations from families with mutually disjoint supports freely permuted by `G`. The pairs of terms
`𝒰_{g_{q₂}}(e^{(q̃₂)})` (`q₂ ∈ f̃`) of `A(e, f̃)` and `𝒰_{g_{q₂'}}(e'^{(q̃₂')})` (`q₂' ∈ f̃'`) of `A(e', f̃')` that have
non-empty overlapping supports are in one-to-one correspondence (`(q₂, q₂') ↦ (q₂', q₂)`) with the
pairs `𝒦 := {(q₂, g · q₂) ∈ f̃' × f̃ | Supp(e') ∩ Supp(𝒰_g(e)) ≠ ∅}`. Moreover, the overlapping regions
of different pairs are mutually disjoint. -/
theorem lemma_6 {G Q1 Q2 I I' : Type} [Group G] (act1 : Q1 → G → Q1) (act2 : G → Q2 → Q2) (c : G → Cliff1)
    (rep2 : Q2 → Q2) (elt2 : Q2 → G) (hact1 : IsRightAction act1) (hfree1 : IsFreeRight act1)
    (hact2 : IsLeftAction act2) (hfree2 : IsFreeLeft act2) (hc : IsCliffRep c)
    (hsec : IsLeftSection act2 rep2 elt2)
    (E : I → Pauli Q1) (E' : I' → Pauli Q1) (hE : IsExcFamily act1 E)
    (hE' : IsExcFamily act1 E') (F F' : Pauli Q2) (i : I) (i' : I') :
    (∀ q2 q2' : Q2,
      (q2 ∈ F.support ∧ q2' ∈ F'.support ∧
        ((termE act1 c rep2 elt2 (E i) q2).support ∩
          (termE act1 c rep2 elt2 (E' i') q2').support).Nonempty) ↔
      (q2', q2) ∈ lemma6K act1 act2 c (E i) (E' i') F F') ∧
    ∀ a b a' b' : Q2, (a, b) ≠ (a', b') →
      a ∈ F.support → b ∈ F'.support → a' ∈ F.support → b' ∈ F'.support →
      Disjoint ((termE act1 c rep2 elt2 (E i) a).support ∩
          (termE act1 c rep2 elt2 (E' i') b).support)
        ((termE act1 c rep2 elt2 (E i) a').support ∩
          (termE act1 c rep2 elt2 (E' i') b').support) := by sorry

end CoupledLayerCodes
