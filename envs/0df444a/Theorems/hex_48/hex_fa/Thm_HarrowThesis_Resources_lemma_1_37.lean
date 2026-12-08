-- Prove2me | Theorems.hex_48.hex_fa.Thm_HarrowThesis_Resources_lemma_1_37
-- name    : HarrowThesis.Resources.lemma_1_37
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:31.622611+00:00
-- url     : https://prove2.me/theorems/48fa7546-6ca2-5256-862a-6eac2c73af27
-- title:
--   Lemma 1.37 (Cancellation) — α + γ ≥ β + γ implies α + oγ ≥ β
-- statement:
--   For $\alpha,\beta,\gamma\in\mathcal R$: if $\alpha+\gamma\ge\beta+\gamma$, then $\alpha+o\gamma\ge\beta$, i.e. $\alpha+w\gamma\ge\beta$ for every $w>0$ (Definition 1.33).
--
--   Differences from the source:
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "any integer k" in (1.11) and "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0; k = 0 in (1.11) would empty R
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Lemma 1.37, p. 42

import Mathlib
import Definitions.hex_c3.hex_f6.Def_HarrowThesis_Resources_AsymRes

open scoped Matrix ComplexOrder MatrixMap Kronecker

namespace HarrowThesis.Resources

/-- **Lemma 1.37 (Cancellation)**, Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, p. 42. For `α, β, γ ∈ R`, if
`α + γ ≥ β + γ`, then `α + oγ ≥ β`. -/
theorem lemma_1_37 (α β γ : AsymRes) (hα : α.InR) (hβ : β.InR) (hγ : γ.InR)
    (h : (α + γ).Ge (β + γ)) : α.GePlusO γ β := by sorry

end HarrowThesis.Resources
