-- Prove2me | Theorems.hex_d2.hex_7d.Thm_HarrowThesis_Resources_theorem_1_40
-- name    : HarrowThesis.Resources.theorem_1_40
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:25:19.278685+00:00
-- url     : https://prove2.me/theorems/d27d7fe0-ea9f-5fb4-816b-de5bcc616d91
-- title:
--   Theorem 1.40 (Absolutization) — [q→q:τ] ≥ [q→q], [[c→c:τ]] ≥ [q→qq], [c→c:τ] ≥ [c→c]
-- statement:
--   The following resource inequalities hold (Definition 1.18 resources, Definition 1.16 inequality):
--   1. $[q\to q:\tau]\ge[q\to q]$;
--   2. $[\![c\to c:\tau]\!]\ge[q\to qq]$, where $[q\to qq]$ is the cobit $[\![c\to c]\!]=\langle\Delta_2\rangle$;
--   3. $[c\to c:\tau]\ge[c\to c]$.
--
--   Differences from the source:
--   - reading: [[c → c : τ]] ≥ [q → qq] → cobitTau ≥ cobit, i.e. ⟨Δ₂ : τ₂⟩ ≥ ⟨Δ₂⟩; reason: [q → qq] is not defined in Chapter 1; the footnote on p. 77 says other work uses [q → qq] for the cobit [[c → c]] = ⟨Δ₂⟩ (Definition 1.18), and the proof says cases 2 and 3 are identical to case 1 (Lemma 1.11 for Δ_d)
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "any integer k" in (1.11) and "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0; k = 0 in (1.11) would empty R
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Theorem 1.40, p. 43

import Mathlib
import Definitions.hex_31.hex_01.Def_HarrowThesis_Resources_UnitRes

open scoped Matrix ComplexOrder MatrixMap Kronecker

namespace HarrowThesis.Resources

/-- **Theorem 1.40 (Absolutization)**, Harrow, *Applications of coherent classical communication and the Schur transform to quantum
information theory*, arXiv:quant-ph/0512255v1, p. 43. 1. `[q → q : τ] ≥ [q → q]`;
2. `[[c → c : τ]] ≥ [q → qq]` (the cobit `[[c → c]] = ⟨Δ₂⟩`); 3. `[c → c : τ] ≥ [c → c]`. -/
theorem theorem_1_40 : qubitTau.Ge qubit ∧ cobitTau.Ge cobit ∧ cbitTau.Ge cbit := by sorry

end HarrowThesis.Resources
