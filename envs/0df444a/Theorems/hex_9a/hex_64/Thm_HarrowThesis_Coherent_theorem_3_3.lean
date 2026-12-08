-- Prove2me | Theorems.hex_9a.hex_64.Thm_HarrowThesis_Coherent_theorem_3_3
-- name    : HarrowThesis.Coherent.theorem_3_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:40:21.009487+00:00
-- url     : https://prove2.me/theorems/9a64c055-85be-5256-a845-0f5d9afb8505
-- title:
--   Theorem 3.3 (Rule I) — coherently decoupled input cbits can be replaced: α + R[c → c : τ] ≥ β gives α + (R/2)[q → q] ≥ β + (R/2)[q q]
-- statement:
--   Let $\alpha,\beta\in\mathcal R$ (quantum resources) and $R>0$. If $\alpha+R\,[c\to c:\tau]\ge\beta$, where $[c\to c:\tau]=\langle\overline{\mathrm{id}}_2:\tau_2\rangle$ is the cbit relative to the maximally mixed input, and the classical resource $R\,[c\to c:\tau]$ is coherently decoupled (Definitions 1.13 and 1.21: the protocols witnessing the inequality can be chosen so that, in the QP formalism and after local corrections of Alice's and Bob's junk conditioned on the messages, the copies $Z$ of the classical messages are $\varepsilon$-independent of the reference, the outputs, the junk and the channel environments, for every input extending the test state), then
--   $$\alpha+\tfrac R2\,[q\to q]\ge\beta+\tfrac R2\,[q\,q].$$
--
--   Differences from the source:
--   - reading: "for some quantum resources α, β ∈ R" → α, β with α.InR and β.InR, their entries tagged quantum in the decoupling test (isometrically extended in the QP formalism, never copied into Z); reason: in Definition 1.21 "quantum resources" contrasts α, β with the classical resource γ whose variables are copied into Z; it says how the resources are treated, not an extra property (every resource is embedded in the QP formalism, p. 23)
--   - reading: "the classical resource R[c → c : τ] is coherently decoupled" (Definitions 1.13, 1.21: QP view, Z = copies of the classical variables, final state σ^{ZRABA*B*E}) → CohDecGeIn α (R • cbitTau) β: the protocols that witness Definition 1.16 are also ε-coherently decoupled; Z = Δ-copies of the outputs of the classical entries, which also stand for the classical channels' own environments (the copy |x⟩^E of p. 78), so no separate environment is kept for a classical entry; the quantum side holds the reference, the outputs, the junk of the isometrically extended local operations and the environments of the isometrically extended channels; message-controlled local isometries of Alice and Bob on their junk are allowed, fixed before the input; reason: Definition 1.13 is informal; p. 23 lets a party reset a subsystem by a local unitary conditional on a known classical outcome, and the proof of Rule I (p. 87) counts Bob's copy of x as classical and lets him apply U_x; A*B* (the relative inputs) are consumed by the protocol, so the output systems are R, A, B, E and the junk
--   - reading: Definition 1.13: "copies of all the classical variables associated with the resource (N : ω)^{ℓ′}" → copies of the variables of the classical resource (the entries of γ); reason: (N : ω)^{ℓ′} is the quantum resource; the sentence decouples the classical resource (N̄ : ω̄)^ℓ, as in Definition 1.12 and the first sentence of Definition 1.13
--   - encoding: "all channels are isometrically extended" (some isometric extension) → the fixed extension stine M with environment In × Out; reason: two isometric extensions differ by an isometry of the environment, and trace distances are invariant under isometries of the quantum systems; same instances
--   - encoding: the rate R of R[c → c : τ], R[c → c], R[c c] (a real number, nonnegative) → 0 < R; reason: multiplication of resources is defined only by positive reals (Definition 1.20, p. 37), so R = 0 has no meaning in the source
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "any integer k" in (1.11) and "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0; k = 0 in (1.11) would empty R
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Theorem 3.3, p. 81

import Mathlib
import Definitions.hex_0e.hex_6a.Def_HarrowThesis_Coherent_Decoupled

open scoped Matrix ComplexOrder MatrixMap

namespace HarrowThesis.Coherent

/-- **Theorem 3.3 (Rule I)**, Harrow, *Applications of coherent classical communication and the
Schur transform to quantum information theory*, arXiv:quant-ph/0512255v1, p. 81. If, for some
quantum resources `α, β ∈ R` and a rate `R > 0`, `α + R [c → c : τ] ≥ β` and the classical
resource `R [c → c : τ]` is coherently decoupled (Definitions 1.13 and 1.21), then
`α + (R/2) [q → q] ≥ β + (R/2) [q q]`. -/
theorem theorem_3_3 (α β : AsymRes) (R : ℝ) (hα : α.InR) (hβ : β.InR) (hR : 0 < R)
    (h : CohDecGeIn α (R • cbitTau) β) :
    (α + (R / 2) • qubit).Ge (β + (R / 2) • ebit) := by sorry

end HarrowThesis.Coherent
