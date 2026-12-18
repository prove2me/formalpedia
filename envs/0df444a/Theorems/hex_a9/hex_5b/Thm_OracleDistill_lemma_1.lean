-- Prove2me | Theorems.hex_a9.hex_5b.Thm_OracleDistill_lemma_1
-- name    : OracleDistill.lemma_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:32:21.961055+00:00
-- url     : https://prove2.me/theorems/a95b6040-e5c0-5503-8b04-917c27ddb35d
-- title:
--   Lemma 1 — seven trace/diamond-norm facts (i)-(vii)
-- statement:
--   (Trace and diamond norm facts; arXiv:2609.31596v1, Lemma 1, p. 30). Let `Λ, Λ₁, Λ₂, Λ₃` be quantum channels with the same input space, where `Λ₁, Λ₂, Λ₃` also share their output space, and let `ρ, σ` be states on the input space, possibly entangled with a reference system on which all channels act as the identity. Then (i) `‖Λ₁(ρ) − Λ₂(ρ)‖₁ ≤ ‖Λ₁ − Λ₂‖⋄`, (ii) `‖Λ(ρ) − Λ(σ)‖₁ ≤ ‖ρ − σ‖₁`, (iii) `‖Λ₁ − Λ₂‖⋄ ≤ 2`, (iv) `‖∑ᵢ pᵢΛᵢ − Λ‖⋄ ≤ ∑ᵢ pᵢ‖Λᵢ − Λ‖⋄` for any probability distribution `pᵢ` and channels `Λᵢ`, (v) `‖Λ₁ − Λ₃‖⋄ ≤ ‖Λ₁ − Λ₂‖⋄ + ‖Λ₂ − Λ₃‖⋄`, (vi) `‖Θ∘Λ₁∘Ψ − Θ∘Λ₂∘Ψ‖⋄ ≤ ‖Λ₁ − Λ₂‖⋄` for any channels `Θ`, `Ψ` composable with `Λ₁`, `Λ₂`, (vii) `‖Λ₁ ⊗ I_B − Λ₂ ⊗ I_B‖⋄ = ‖Λ₁ − Λ₂‖⋄` for any register `B`. The reference system is any finite register `R`; a register `B` is nonempty.
--
--   Differences from the source:
--   - encoding: quantum channels on input/output spaces, states possibly entangled with a reference system, any register B → finite-dimensional linear maps with a finite Kraus representation (IsChannel); the reference is any finite type R; B is any nonempty finite type; ‖·‖⋄ = dnorm, the supremum over references ℂ^k; reason: finite-dimensional Lean model; a register has dimension at least 1; same instances
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 1, p. 30

import Mathlib
import Definitions.hex_1a.hex_0e.Def_OracleDistill_Channels

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 1** (Trace and diamond norm facts; arXiv:2609.31596v1, Lemma 1, p. 30). Let `Λ, Λ₁, Λ₂,
Λ₃` be quantum channels with the same input space, where `Λ₁, Λ₂, Λ₃` also share their output space,
and let `ρ, σ` be states on the input space, possibly entangled with a reference system on which
all channels act as the identity. Then (i) `‖Λ₁(ρ) − Λ₂(ρ)‖₁ ≤ ‖Λ₁ − Λ₂‖⋄`,
(ii) `‖Λ(ρ) − Λ(σ)‖₁ ≤ ‖ρ − σ‖₁`, (iii) `‖Λ₁ − Λ₂‖⋄ ≤ 2`,
(iv) `‖∑ᵢ pᵢΛᵢ − Λ‖⋄ ≤ ∑ᵢ pᵢ‖Λᵢ − Λ‖⋄` for any probability distribution `pᵢ` and channels `Λᵢ`,
(v) `‖Λ₁ − Λ₃‖⋄ ≤ ‖Λ₁ − Λ₂‖⋄ + ‖Λ₂ − Λ₃‖⋄`,
(vi) `‖Θ∘Λ₁∘Ψ − Θ∘Λ₂∘Ψ‖⋄ ≤ ‖Λ₁ − Λ₂‖⋄` for any channels `Θ`, `Ψ` composable with `Λ₁`, `Λ₂`,
(vii) `‖Λ₁ ⊗ I_B − Λ₂ ⊗ I_B‖⋄ = ‖Λ₁ − Λ₂‖⋄` for any register `B`.
The reference system is any finite register `R`; a register `B` is nonempty. -/
theorem lemma_1 :
    (∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (Λ₁ Λ₂ : Superop a b) (R : Type) [Fintype R] [DecidableEq R] (ρ : Matrix (a × R) (a × R) ℂ),
      IsChannel Λ₁ → IsChannel Λ₂ → IsDensity ρ →
        traceNorm (tensorMap Λ₁ (idS R) ρ - tensorMap Λ₂ (idS R) ρ) ≤ dnorm (Λ₁ - Λ₂)) ∧
    (∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (Λ : Superop a b) (R : Type) [Fintype R] [DecidableEq R] (ρ σ : Matrix (a × R) (a × R) ℂ),
      IsChannel Λ → IsDensity ρ → IsDensity σ →
        traceNorm (tensorMap Λ (idS R) ρ - tensorMap Λ (idS R) σ) ≤ traceNorm (ρ - σ)) ∧
    (∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (Λ₁ Λ₂ : Superop a b), IsChannel Λ₁ → IsChannel Λ₂ → dnorm (Λ₁ - Λ₂) ≤ 2) ∧
    (∀ {a b ι : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype ι]
      (p : ι → ℝ) (Λs : ι → Superop a b) (Λ : Superop a b), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
      (∀ i, IsChannel (Λs i)) → IsChannel Λ →
        dnorm ((∑ i, ((p i : ℝ) : ℂ) • Λs i) - Λ) ≤ ∑ i, p i * dnorm (Λs i - Λ)) ∧
    (∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (Λ₁ Λ₂ Λ₃ : Superop a b), IsChannel Λ₁ → IsChannel Λ₂ → IsChannel Λ₃ →
        dnorm (Λ₁ - Λ₃) ≤ dnorm (Λ₁ - Λ₂) + dnorm (Λ₂ - Λ₃)) ∧
    (∀ {a b c d : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] [Fintype c]
      [DecidableEq c] [Fintype d] [DecidableEq d]
      (Θ : Superop b c) (Λ₁ Λ₂ : Superop a b) (Ψ : Superop d a),
      IsChannel Θ → IsChannel Λ₁ → IsChannel Λ₂ → IsChannel Ψ →
        dnorm (Θ ∘ₗ Λ₁ ∘ₗ Ψ - Θ ∘ₗ Λ₂ ∘ₗ Ψ) ≤ dnorm (Λ₁ - Λ₂)) ∧
    (∀ {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
      (Λ₁ Λ₂ : Superop a b) (B : Type) [Fintype B] [DecidableEq B] [Nonempty B],
      IsChannel Λ₁ → IsChannel Λ₂ →
        dnorm (tensorMap Λ₁ (idS B) - tensorMap Λ₂ (idS B)) = dnorm (Λ₁ - Λ₂)) := by sorry

end OracleDistill
