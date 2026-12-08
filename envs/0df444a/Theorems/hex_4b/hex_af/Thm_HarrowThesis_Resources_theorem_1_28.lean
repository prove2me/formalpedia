-- Prove2me | Theorems.hex_4b.hex_af.Thm_HarrowThesis_Resources_theorem_1_28
-- name    : HarrowThesis.Resources.theorem_1_28
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:10.907196+00:00
-- url     : https://prove2.me/theorems/4baf191b-d54d-5258-a0d1-887939aea9d0
-- title:
--   Theorem 1.28 — ≥ is a partial order on the equivalence classes R̃
-- statement:
--   On the set $\widetilde{\mathcal R}$ of equivalence classes (Definition 1.26), for all $\tilde\alpha,\tilde\beta,\tilde\gamma\in\widetilde{\mathcal R}$:
--   1. $\tilde\alpha\ge\tilde\alpha$ (reflexivity);
--   2. if $\tilde\alpha\ge\tilde\beta$ and $\tilde\beta\ge\tilde\gamma$ then $\tilde\alpha\ge\tilde\gamma$ (transitivity);
--   3. if $\tilde\alpha\ge\tilde\beta$ and $\tilde\beta\ge\tilde\alpha$ then $\tilde\alpha=\tilde\beta$ (antisymmetry).
--
--   Differences from the source:
--   - encoding: equivalence classes α̃ and the set R̃ with ≥, + and · (Definition 1.26) → sets of resources (AsymRes.cls, ResClasses) with ClassGe, classAdd, classSmul; equalities of classes are equalities of sets; reason: Definition 1.26 defines the class as a set and + and · as unions; same objects
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "any integer k" in (1.11) and "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0; k = 0 in (1.11) would empty R
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Theorem 1.28, p. 40

import Mathlib
import Definitions.hex_cc.hex_88.Def_HarrowThesis_Resources_ResClass

open scoped Matrix ComplexOrder MatrixMap Kronecker

namespace HarrowThesis.Resources

/-- **Theorem 1.28**, Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, p. 40. The relation `≥` is a partial order on
`R̃`: 1. `α̃ ≥ α̃`; 2. if `α̃ ≥ β̃` and `β̃ ≥ γ̃` then `α̃ ≥ γ̃`; 3. if `α̃ ≥ β̃` and `β̃ ≥ α̃` then
`α̃ = β̃`. -/
theorem theorem_1_28 :
    (∀ A ∈ ResClasses, ClassGe A A) ∧
    (∀ A ∈ ResClasses, ∀ B ∈ ResClasses, ∀ C ∈ ResClasses,
      ClassGe A B → ClassGe B C → ClassGe A C) ∧
    (∀ A ∈ ResClasses, ∀ B ∈ ResClasses, ClassGe A B → ClassGe B A → A = B) := by sorry

end HarrowThesis.Resources
