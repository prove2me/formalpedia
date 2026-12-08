-- Prove2me | Theorems.hex_6d.hex_a1.Thm_HarrowThesis_Coherent_theorem_3_4
-- name    : HarrowThesis.Coherent.theorem_3_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T14:40:13.552499+00:00
-- url     : https://prove2.me/theorems/6da1270d-3a4f-5578-9fc5-a8e4f3779622
-- title:
--   Theorem 3.4 (Rule O) — coherently decoupled output cbits become half ebits and half qubits: α ≥ β + R[c → c] gives α ≥ β + (R/2)[q q] + (R/2)[q → q]
-- statement:
--   Let $\alpha,\beta\in\mathcal R$ (quantum resources) and $R>0$. If $\alpha\ge\beta+R\,[c\to c]$ and the classical resource $R\,[c\to c]$ is (coherently) decoupled with respect to this resource inequality (Definitions 1.14 and 1.21: the protocols witnessing it, with output $\mathbf S[\beta_m]\otimes\mathbf S[(R[c\to c])_m]$, can be chosen so that, in the QP formalism and after local corrections of Alice's and Bob's junk conditioned on the message, the copies of the uniformly distributed cbit input and the cbit outputs are $\varepsilon$-independent of all quantum systems: reference, quantum outputs, junk and channel environments), then
--   $$\alpha\ge\beta+\tfrac R2\,[q\,q]+\tfrac R2\,[q\to q].$$
--
--   Differences from the source:
--   - reading: "for some quantum resources α, β ∈ R" → α, β with α.InR and β.InR, their entries tagged quantum in the decoupling test (isometrically extended in the QP formalism, never copied into Z); reason: in Definition 1.21 "quantum resources" contrasts α, β with the classical resource γ whose variables are copied into Z; it says how the resources are treated, not an extra property (every resource is embedded in the QP formalism, p. 23)
--   - reading: "the classical resource is decoupled with respect to the RI" (Definitions 1.14, 1.21) → CohDecGeOut α β (R • cbit): ε-coherent decoupling of the output resource (Definition 1.14) in the QP formalism; Z = copy of the cbit input A1, the cbit output registers themselves (Bob's B1, Alice's output; moved into Z rather than copied, since they are classical and Q holds only the quantum systems) and the side outputs; message-controlled local isometries on the junk allowed; reason: Definition 1.14 is the only decoupling defined for output resources, and p. 78 states Rule O for "coherently decoupled cbits (cf. Definition 1.14)"; the corrections are read as for Definition 1.13 (p. 23, p. 89: "Based on the outcome x′ of his measurement, Bob performs some unitary U_x′")
--   - reading: Definition 1.14 does not say with which input the classical resource P1 is tested → the uniformly distributed message on the input of the cbits, copied into Z; every extension of the quantum part's test state; reason: the proof of Rule O (p. 89) tests decoupling with the uniform message D⁻¹ Σ_x, and p. 81 asks that "the classical message be (almost) uniformly random"
--   - encoding: output S[(β + R[c → c])_m] of Definition 1.16 → S[β_m] ⊗ S[(R[c → c])_m], the form (P2 ⊗ P1 : Ω2 ⊗ Ω1) of Definition 1.14; reason: tensorList (β_m ++ γ_m) and tensorList β_m ⊗ tensorList γ_m are the same finite resource up to a fixed regrouping of Alice's and of Bob's subsystems, so the same protocols achieve them with the same errors
--   - encoding: "all channels are isometrically extended" (some isometric extension) → the fixed extension stine M with environment In × Out; reason: two isometric extensions differ by an isometry of the environment, and trace distances are invariant under isometries of the quantum systems; same instances
--   - encoding: the rate R of R[c → c : τ], R[c → c], R[c c] (a real number, nonnegative) → 0 < R; reason: multiplication of resources is defined only by positive reals (Definition 1.20, p. 37), so R = 0 has no meaning in the source
--   - encoding: finite quantum systems A, B, … with density operators and quantum operations (QQ formalism, all spaces finite, p. 21) → finite types; states = PSD trace-one matrices; joint system AB = product type; operations = completely positive trace-preserving MatrixMap (Schrödinger picture); reason: every finite-dimensional Hilbert space with a basis is ℂ^X for a finite set X; same instances
--   - encoding: depth-ℓ resource = unordered collection; a protocol selects a permutation π (Definition 1.7); sequences (α_n)_{n≥1}; floors ⌊·⌋ → a list of finite resources; a protocol is built for the list order and Achieves allows any rearrangement L′ ~ L; sequences indexed from n = 0 (α_0 is data, referred to by (1.10) at n = 1 and by zα for zn < 1); Nat.floor and natural-number division; reason: choosing π is choosing the order of use, so the class of protocols is the same; same instances
--   - reading: "any integer k" in (1.11) and "there exists an integer k" in Definition 1.16 → k ≥ 1; reason: ⌊n/k⌋ and "k sequential uses" are meaningless for k ≤ 0; k = 0 in (1.11) would empty R
--   - reading: (1.6) "for every ζ1 ⊃ ω1, ζ2 := (E_A ⊗ E_B)ζ1 ⊃ ω2" → every state on A′₂B′₂ extending ω2 is mapped by E_A ⊗ E_B to an extension of ω1; reason: E_A ⊗ E_B : A′₂B′₂ → A′₁B′₁ can only act on states of A′₂B′₂; the printed direction does not type-check, and "valid simulation" means valid inputs of N2 are encoded into valid inputs of N1
--   - reading: η-validity ‖P̂_i(Ω) − ω_π(i)‖₁ ≤ η (Definition 1.7), with Ω the test state on A^rel B^rel only → the bound holds for every input state of A′B′ whose restriction to A^rel B^rel is Ω; reason: P_i also acts on the absolute inputs, so P̂_i(Ω) is determined only after fixing an extension of Ω; the book quantifies over extensions in (1.6) and Definition 1.12
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Theorem 3.4, p. 81

import Mathlib
import Definitions.hex_0e.hex_6a.Def_HarrowThesis_Coherent_Decoupled

open scoped Matrix ComplexOrder MatrixMap

namespace HarrowThesis.Coherent

/-- **Theorem 3.4 (Rule O)**, Harrow, *Applications of coherent classical communication and the
Schur transform to quantum information theory*, arXiv:quant-ph/0512255v1, p. 81. If, for some
quantum resources `α, β ∈ R` and a rate `R > 0`, `α ≥ β + R [c → c]` and the classical resource is
(coherently) decoupled with respect to the resource inequality (Definitions 1.14 and 1.21), then
`α ≥ β + (R/2) [q q] + (R/2) [q → q]`. -/
theorem theorem_3_4 (α β : AsymRes) (R : ℝ) (hα : α.InR) (hβ : β.InR) (hR : 0 < R)
    (h : CohDecGeOut α β (R • cbit)) :
    α.Ge (β + (R / 2) • ebit + (R / 2) • qubit) := by sorry

end HarrowThesis.Coherent
