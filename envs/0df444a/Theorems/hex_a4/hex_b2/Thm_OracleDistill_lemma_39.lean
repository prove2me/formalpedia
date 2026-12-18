-- Prove2me | Theorems.hex_a4.hex_b2.Thm_OracleDistill_lemma_39
-- name    : OracleDistill.lemma_39
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:53:31.976042+00:00
-- url     : https://prove2.me/theorems/a4b215e7-5a9b-5eb9-aa81-b06b85d25a6e
-- title:
--   Lemma 39 — one query changes the overlap by ≤ 2Σ√(ΛC1ΛC2) over disagreeing inputs
-- statement:
--   (Change in overlap from a single query; arXiv:2609.31596v1, Lemma 39, p. 83). Let `P₁`, `P₂` be projectors onto two codespaces on a system containing the `n` designated qubits and the `m`-qubit response register, each satisfying the KLC for `r` errors, with KL matrices `C₁`, `C₂`. Then for any `|ψ₁⟩` in the range of `P₁`, any `|ψ₂⟩` in the range of `P₂`, and any Boolean oracles `O_f`, `O_g`: `|⟨ψ₁|ψ₂⟩ − ⟨ψ₁|O_f† O_g|ψ₂⟩| ≤ 2 ∑_{x: f(x)≠g(x)} √(Λ_{C₁}(x) Λ_{C₂}(x))` (F20). Reading: `|ψ₁⟩`, `|ψ₂⟩` are unit vectors (states). The system is `Bits n × (Bits m × A)`.
--
--   Differences from the source:
--   - reading: any |ψ₁⟩ in the range of P₁, any |ψ₂⟩ in the range of P₂ → unit vectors ψ₁, ψ₂ with P_i ψ_i = ψ_i; reason: reading R5: the proof applies Lemma 36 to normalized states; both sides are not homogeneous of the same degree
--   - encoding: a system containing the n designated qubits and the m-qubit response register → Bits n × (Bits m × A), A any finite register; reason: same instances
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 39, p. 83

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels
import Definitions.hex_a1.hex_3c.Def_OracleDistill_Oracles
import Definitions.hex_f6.hex_c5.Def_OracleDistill_Protocol

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 39** (Change in overlap from a single query; arXiv:2609.31596v1, Lemma 39, p. 83). Let
`P₁`, `P₂` be projectors onto two codespaces on a system containing the `n` designated qubits and the
`m`-qubit response register, each satisfying the KLC for `r` errors, with KL matrices `C₁`, `C₂`.
Then for any `|ψ₁⟩` in the range of `P₁`, any `|ψ₂⟩` in the range of `P₂`, and any Boolean oracles
`O_f`, `O_g`: `|⟨ψ₁|ψ₂⟩ − ⟨ψ₁|O_f† O_g|ψ₂⟩| ≤ 2 ∑_{x: f(x)≠g(x)} √(Λ_{C₁}(x) Λ_{C₂}(x))` (F20).
Reading: `|ψ₁⟩`, `|ψ₂⟩` are unit vectors (states). The system is `Bits n × (Bits m × A)`. -/
theorem lemma_39 {n m : ℕ} {A : Type} [Fintype A] [DecidableEq A] (r : ℕ)
    (P₁ P₂ : Matrix (Bits n × (Bits m × A)) (Bits n × (Bits m × A)) ℂ) (h₁ : IsProj P₁)
    (h₂ : IsProj P₂) (C₁ C₂ : Matrix (Kr n r) (Kr n r) ℂ) (hK₁ : KLC r P₁ C₁) (hK₂ : KLC r P₂ C₂)
    (ψ₁ ψ₂ : Bits n × (Bits m × A) → ℂ) (hψ₁ : IsUnitVec ψ₁) (hψ₂ : IsUnitVec ψ₂)
    (hr₁ : P₁ *ᵥ ψ₁ = ψ₁) (hr₂ : P₂ *ᵥ ψ₂ = ψ₂) (f g : Bits n → Bits m) :
    ‖ip ψ₁ ψ₂ - ip ψ₁ ((reindex (regroup n m A) (regroup n m A)
        (((boolOracleU f)ᴴ * boolOracleU g) ⊗ₖ (1 : Matrix A A ℂ))) *ᵥ ψ₂)‖ ≤
      2 * ∑ x : Bits n, if f x ≠ g x then
        Real.sqrt (christoffel C₁ x * christoffel C₂ x) else 0 := by sorry

end OracleDistill
