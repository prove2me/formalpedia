-- Prove2me | Theorems.hex_a3.hex_15.Thm_HarrowThesis_Resources_lemma_1_17
-- name    : HarrowThesis.Resources.lemma_1_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:21:40.765477+00:00
-- url     : https://prove2.me/theorems/a31500dc-0dac-5abc-95b2-0d5d907b3fb8
-- title:
--   Lemma 1.17 (Flattening) — a one-way input resource needs no sequential depth
-- statement:
--   Suppose $\alpha,\beta\in\mathcal R$, $\alpha\ge\beta$, and $\alpha$ is a one-way resource (it consists entirely of static resources $\mathcal A_\rho$ and of dynamic resources which leave nothing on Alice's side and take no input from Bob, e.g. $\mathcal N^{A'\to BE}$). Then for any $\varepsilon,\delta>0$, for sufficiently large $n$ there is an $\varepsilon$-valid protocol $\mathbf P^{(n)}$ on $\alpha_n$ such that $\|\mathbf P^{(n)}[\alpha_n]-\mathbf S[\beta_{\lfloor(1-\delta)n\rfloor}]\|\le\varepsilon$.
--
--   Differences from the source:
--   - reading: "one-way" resource: static resources (A_ρ) and dynamic resources which leave nothing on Alice's side (e.g. N^{A′→BE}) → each finite resource is static (one-dimensional inputs on both sides) or has a one-dimensional Alice output and a one-dimensional Bob input; reason: the example N^{A′→BE} has no Bob input, and the proof needs it ("Bob can wait until all of Alice's operations are finished")
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "any integer k" in (1.11) and "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0; k = 0 in (1.11) would empty R
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Lemma 1.17, p. 36

import Mathlib
import Definitions.hex_c3.hex_f6.Def_HarrowThesis_Resources_AsymRes

open scoped Matrix ComplexOrder MatrixMap Kronecker

namespace HarrowThesis.Resources

/-- **Lemma 1.17 (Flattening)**, Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, p. 36. Suppose `α ≥ β` and `α` is a
one-way resource (only static resources `A_ρ` and dynamic resources which leave nothing on Alice's
side, like `N^{A′→BE}`). Then for any `ε, δ > 0`, for sufficiently large `n` there is an `ε`-valid
protocol `P^{(n)}` on `α_n` with `‖P^{(n)}[α_n] − S[β_{⌊(1−δ)n⌋}]‖ ≤ ε`. -/
theorem lemma_1_17 (α β : AsymRes) (hα : α.InR) (hβ : β.InR) (hαβ : α.Ge β)
    (h1 : α.IsOneWay) :
    ∀ ε δ : ℝ, 0 < ε → 0 < δ → ∃ N : ℕ, ∀ n ≥ N,
      Achieves (α.seq n) (standardProtocol (β.seq ⌊(1 - δ) * (n : ℝ)⌋₊)) ε ε := by sorry

end HarrowThesis.Resources
