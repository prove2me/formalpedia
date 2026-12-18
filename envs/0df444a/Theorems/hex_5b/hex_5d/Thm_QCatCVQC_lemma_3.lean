-- Prove2me | Theorems.hex_5b.hex_5d.Thm_QCatCVQC_lemma_3
-- name    : QCatCVQC.lemma_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:34:51.455874+00:00
-- url     : https://prove2.me/theorems/5b5d20fe-7549-5243-8d5a-29db4333323c
-- title:
--   Lemma 3 — state preservation under repetition
-- statement:
--   Suppose each repetition satisfies the completeness and state-preservation guarantee of Definition 11 with $\mu_1=\delta$, $\mu_2=\beta$: on every joint pure input supported on valid witnesses and an untouched register $\mathcal B$, the accepting outcomes that leave the conditional state within trace distance $\delta$ have probability at least $1-\beta$. Then for every such input, $k$ sequential or parallel repetitions give a final state whose average over the randomness and outcomes is within trace distance $k(\delta+\beta)$ of the input, and for every $\tau>0$ the conditional final state is farther than $\tau$ from the input with probability at most $k(\delta+\beta)/\tau^2$.
--
--   Parallel repetition coherently copies the witness $|w\rangle\mapsto|w\rangle^{\otimes k}$, runs repetition $j$ on copy $j$, and uncopies.
--
--   Differences from the source:
--   - generalization: k repetitions of a witness-preserving argument → k arbitrary instruments (trace preserving, with an accept label) each satisfying the guarantee of Definition 11; reason: the proof uses only this guarantee; protocol repetitions are such instruments
--   - encoding: error parameters δ, β → hypothesis δ ≥ 0; reason: δ is a trace-distance bound; a negative δ makes the guarantee force β ≥ 1 and the bound k(δ+β) meaningless
--   - encoding: parallel repetition → copy |w⟩ ↦ |w⟩^{⊗(k+1)}, instrument j on copy j, uncopy w_j ↦ w_j ⊕ w_0, discard copies 1…k; reason: the copy/uncopy of the proof (p. 29)
-- source:
--   Kalai, Khurana, Raizes, How to Classically Verify a Quantum Cat without Killing it, arXiv:2602.09282v2, p. 29 (PDF 32), Lemma 3

import Mathlib
import Definitions.hex_e6.hex_98.Def_QCatCVQC_NP_Defs

set_option autoImplicit false

open scoped Matrix ComplexOrder Kronecker

namespace QCatCVQC

open QAlgorithms.Complexity QiOPoQ QAdvFew.PoQOracle

/-- **Lemma 3** (arXiv:2602.09282v2, p. 29, PDF 32). Suppose each repetition satisfies the completeness
and state-preservation guarantee of Definition 11 with `μ₁ = δ`, `μ₂ = β`. For every input as in that
definition (a joint pure state supported on valid witnesses and an untouched external register `B`),
`k` sequential (or parallel) repetitions produce a final state whose average over the protocol
randomness and measurement outcomes is within trace distance `k(δ + β)` of the input, and for every
`τ > 0` the final state conditioned on these choices and outcomes is at trace distance greater than `τ`
from the input with probability at most `k(δ + β)/τ²`. -/
theorem lemma_3 {w : ℕ} {H : Type} [Fintype H] (valid : Bits w → Prop) (δ β : ℝ) (hδ : 0 ≤ δ)
    (B : Type) [Fintype B] [DecidableEq B] (ψ : Bits w × B → ℂ) (hψ : IsUnitVec ψ)
    (hval : ∀ p, ψ p ≠ 0 → valid p.1) :
    (∀ (k : ℕ) (I : Fin k → Instrument w H), (∀ i, (I i).IsTP) → (∀ i, (I i).Preserves valid δ β) →
      traceDist (∑ h : Fin k → H, seqApply I h (proj ψ)) (proj ψ) ≤ k * (δ + β) ∧
      ∀ τ : ℝ, 0 < τ → (∑ h : Fin k → H,
        if τ < traceDist (((seqApply I h (proj ψ)).trace.re)⁻¹ • seqApply I h (proj ψ)) (proj ψ)
        then (seqApply I h (proj ψ)).trace.re else 0) ≤ k * (δ + β) / τ ^ 2) ∧
    (∀ (k : ℕ) (I : Fin (k + 1) → Instrument w H), (∀ i, (I i).IsTP) →
      (∀ i, (I i).Preserves valid δ β) →
      traceDist (∑ h : Fin (k + 1) → H, parApply I h (proj ψ)) (proj ψ) ≤ (k + 1) * (δ + β) ∧
      ∀ τ : ℝ, 0 < τ → (∑ h : Fin (k + 1) → H,
        if τ < traceDist (((parApply I h (proj ψ)).trace.re)⁻¹ • parApply I h (proj ψ)) (proj ψ)
        then (parApply I h (proj ψ)).trace.re else 0) ≤ (k + 1) * (δ + β) / τ ^ 2) := by sorry

end QCatCVQC
