-- Prove2me | Theorems.hex_70.hex_68.Thm_HarrowThesis_Resources_theorem_1_29
-- name    : HarrowThesis.Resources.theorem_1_29
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:24:15.730659+00:00
-- url     : https://prove2.me/theorems/7068a333-b9b2-5426-aa87-45039b366132
-- title:
--   Theorem 1.29 — R̃ is a cone: (zw)α̃ = z(wα̃), (z+w)α̃ = zα̃+wα̃, z(α̃+β̃) = zα̃+zβ̃, 1α̃ = α̃
-- statement:
--   For $\tilde\alpha,\tilde\beta\in\widetilde{\mathcal R}$ and positive reals $z,w$, with $+$ and multiplication by positive reals of Definition 1.26:
--   1. $(zw)\tilde\alpha=z(w\tilde\alpha)$;
--   2. $(z+w)\tilde\alpha=z\tilde\alpha+w\tilde\alpha$;
--   3. $z(\tilde\alpha+\tilde\beta)=z\tilde\alpha+z\tilde\beta$;
--   4. $1\tilde\alpha=\tilde\alpha$.
--
--   Differences from the source:
--   - encoding: equivalence classes α̃ and the set R̃ with ≥, + and · (Definition 1.26) → sets of resources (AsymRes.cls, ResClasses) with ClassGe, classAdd, classSmul; equalities of classes are equalities of sets; reason: Definition 1.26 defines the class as a set and + and · as unions; same objects
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "any integer k" in (1.11) and "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0; k = 0 in (1.11) would empty R
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Theorem 1.29, p. 40

import Mathlib
import Definitions.hex_cc.hex_88.Def_HarrowThesis_Resources_ResClass

open scoped Matrix ComplexOrder MatrixMap Kronecker

namespace HarrowThesis.Resources

/-- **Theorem 1.29**, Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, p. 40. For classes `α̃, β̃ ∈ R̃` and positive reals
`z, w`: 1. `(zw)α̃ = z(wα̃)`; 2. `(z + w)α̃ = zα̃ + wα̃`; 3. `z(α̃ + β̃) = zα̃ + zβ̃`; 4. `1α̃ = α̃`. -/
theorem theorem_1_29 :
    ∀ A ∈ ResClasses, ∀ B ∈ ResClasses, ∀ z w : ℝ, 0 < z → 0 < w →
      classSmul (z * w) A = classSmul z (classSmul w A) ∧
      classSmul (z + w) A = classAdd (classSmul z A) (classSmul w A) ∧
      classSmul z (classAdd A B) = classAdd (classSmul z A) (classSmul z B) ∧
      classSmul 1 A = A := by sorry

end HarrowThesis.Resources
