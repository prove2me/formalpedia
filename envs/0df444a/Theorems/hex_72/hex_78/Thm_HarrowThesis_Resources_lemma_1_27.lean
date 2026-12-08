-- Prove2me | Theorems.hex_72.hex_78.Thm_HarrowThesis_Resources_lemma_1_27
-- name    : HarrowThesis.Resources.lemma_1_27
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:03.010775+00:00
-- url     : https://prove2.me/theorems/72781d8b-0828-58fd-af7f-c41e3425b8d2
-- title:
--   Lemma 1.27 — classes respect ≥, + and positive scaling: α̃ ≥ β̃ iff α ≥ β, α̃+β̃ = (α+β)~, zα̃ = (zα)~
-- statement:
--   For $\alpha,\beta\in\mathcal R$ and $z>0$:
--   1. $\tilde\alpha\ge\tilde\beta$ iff $\alpha\ge\beta$;
--   2. $\tilde\alpha+\tilde\beta=\widetilde{\alpha+\beta}$;
--   3. $z\tilde\alpha=\widetilde{z\alpha}$,
--   the equalities being equalities of classes (sets of resources), with the operations of Definition 1.26.
--
--   Differences from the source:
--   - encoding: equivalence classes α̃ and the set R̃ with ≥, + and · (Definition 1.26) → sets of resources (AsymRes.cls, ResClasses) with ClassGe, classAdd, classSmul; equalities of classes are equalities of sets; reason: Definition 1.26 defines the class as a set and + and · as unions; same objects
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "any integer k" in (1.11) and "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0; k = 0 in (1.11) would empty R
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Lemma 1.27, p. 40

import Mathlib
import Definitions.hex_cc.hex_88.Def_HarrowThesis_Resources_ResClass

open scoped Matrix ComplexOrder MatrixMap Kronecker

namespace HarrowThesis.Resources

/-- **Lemma 1.27**, Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, p. 40. For resources `α, β` in `R` and `z > 0`:
1. `α̃ ≥ β̃` iff `α ≥ β`; 2. `α̃ + β̃ = (α + β)~`; 3. `zα̃ = (zα)~` (equalities of classes). -/
theorem lemma_1_27 (α β : AsymRes) (hα : α.InR) (hβ : β.InR) (z : ℝ) (hz : 0 < z) :
    (ClassGe α.cls β.cls ↔ α.Ge β) ∧ classAdd α.cls β.cls = (α + β).cls ∧
      classSmul z α.cls = (z • α).cls := by sorry

end HarrowThesis.Resources
