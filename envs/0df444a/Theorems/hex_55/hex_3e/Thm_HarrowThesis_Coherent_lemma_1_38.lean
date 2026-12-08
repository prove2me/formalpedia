-- Prove2me | Theorems.hex_55.hex_3e.Thm_HarrowThesis_Coherent_lemma_1_38
-- name    : HarrowThesis.Coherent.lemma_1_38
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:40:25.705634+00:00
-- url     : https://prove2.me/theorems/553ecb66-bd8d-58df-b820-2a286ea7bf84
-- title:
--   Lemma 1.38 (Recycling common randomness) — incoherently decoupled shared randomness can be recycled: α + R[c c] ≥ β gives α + o[c c] ≥ β
-- statement:
--   Let $\alpha,\beta\in\mathcal R$ and $R>0$. If $\alpha+R\,[c\,c]\ge\beta$ and the $[c\,c]$ is incoherently decoupled in this resource inequality (Definitions 1.12 and 1.21: the protocols witnessing the inequality can be chosen so that the copies $Z$ of the shared random bits are $\varepsilon$-independent of the reference and the outputs, $\|\sigma^{ZRAB}-\sigma^Z\otimes\sigma^{RAB}\|_1\le\varepsilon$, for every input extending the test state), then $\alpha+o\,[c\,c]\ge\beta$ (Definition 1.33: $\alpha+w[c\,c]\ge\beta$ for every $w>0$).
--
--   Differences from the source:
--   - reading: "α" and "β" (resources) → α.InR and β.InR; reason: §1.3 states its inequalities for resources in R (Lemmas 1.36–1.38 and Definition 1.16 are about R)
--   - reading: "the [c c] is incoherently decoupled" (Definitions 1.12, 1.21: QQ formalism, classical systems copied into Z, final state σ^{ZRABA*B*}) → IncDecGeIn α (R • rbit) β: the protocols that witness Definition 1.16 also satisfy ‖σ^{ZRAB} − σ^Z ⊗ σ^{RAB}‖₁ ≤ ε for every extension of the test state, Z = Δ-copies of the outputs of the rbit entries, R the reference and A, B the outputs; reason: A*B* (the relative inputs) are consumed by the protocol; Z includes all copies of the shared random variables, as Definition 1.12 says
--   - encoding: the rate R of R[c → c : τ], R[c → c], R[c c] (a real number, nonnegative) → 0 < R; reason: multiplication of resources is defined only by positive reals (Definition 1.20, p. 37), so R = 0 has no meaning in the source
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "any integer k" in (1.11) and "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0; k = 0 in (1.11) would empty R
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Lemma 1.38, p. 42

import Mathlib
import Definitions.hex_0e.hex_6a.Def_HarrowThesis_Coherent_Decoupled

open scoped Matrix ComplexOrder MatrixMap

namespace HarrowThesis.Coherent

/-- **Lemma 1.38 (Recycling common randomness)**, Harrow, *Applications of coherent classical
communication and the Schur transform to quantum information theory*, arXiv:quant-ph/0512255v1,
pp. 42–43. If `α` and `β` are resources in `R` for which `α + R [c c] ≥ β` (rate `R > 0`), and the
`[c c]` is incoherently decoupled in this resource inequality (Definitions 1.12 and 1.21), then
`α + o [c c] ≥ β` (Definition 1.33). -/
theorem lemma_1_38 (α β : AsymRes) (R : ℝ) (hα : α.InR) (hβ : β.InR) (hR : 0 < R)
    (h : IncDecGeIn α (R • rbit) β) : α.GePlusO rbit β := by sorry

end HarrowThesis.Coherent
