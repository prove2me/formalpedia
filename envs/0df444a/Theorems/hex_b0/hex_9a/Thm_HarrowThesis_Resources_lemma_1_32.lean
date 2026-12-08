-- Prove2me | Theorems.hex_b0.hex_9a.Thm_HarrowThesis_Resources_lemma_1_32
-- name    : HarrowThesis.Resources.lemma_1_32
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:37.210502+00:00
-- url     : https://prove2.me/theorems/b09aa582-ebfe-54da-bc15-b887f7ebb959
-- title:
--   Lemma 1.32 (Closure) — if wα ≥ β for every w > w₀ > 0 then w₀α ≥ β
-- statement:
--   For $\alpha,\beta\in\mathcal R$: if $w_0>0$ and $w\alpha\ge\beta$ for every $w>w_0$, then $w_0\alpha\ge\beta$.
--
--   Differences from the source:
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "any integer k" in (1.11) and "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0; k = 0 in (1.11) would empty R
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Lemma 1.32, p. 41

import Mathlib
import Definitions.hex_c3.hex_f6.Def_HarrowThesis_Resources_AsymRes

open scoped Matrix ComplexOrder MatrixMap Kronecker

namespace HarrowThesis.Resources

/-- **Lemma 1.32 (Closure)**, Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, p. 41. For resources in `R`, if `w₀ > 0`
and `wα ≥ β` for every `w > w₀`, then `w₀α ≥ β`. -/
theorem lemma_1_32 (α β : AsymRes) (hα : α.InR) (hβ : β.InR) (w₀ : ℝ) (hw₀ : 0 < w₀)
    (h : ∀ w : ℝ, w₀ < w → (w • α).Ge β) : (w₀ • α).Ge β := by sorry

end HarrowThesis.Resources
