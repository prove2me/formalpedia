-- Prove2me | Theorems.hex_8b.hex_b0.Thm_SampMinEnt_lemma_B_1
-- name    : SampMinEnt.lemma_B_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:09:21.154256+00:00
-- url     : https://prove2.me/theorems/8bb00c71-220f-5f7d-a663-ac36760de9ab
-- title:
--   Lemma B.1, p. 46 — $\operatorname{tr}_B(Q^\alpha\rho Q^\alpha)\le\sigma_A$ for all $\alpha\in[m]$ implies $\operatorname{tr}_B(Q\rho Q)\le m^2\sigma_A$
-- statement:
--   Let $\{Q^\alpha\}_{\alpha\in[m]}$ be Hermitian operators on $A\otimes B$, $\rho_{AB}\ge0$ and $\sigma_A$ an operator with $\operatorname{tr}_B(Q^\alpha\rho_{AB}Q^\alpha)\le\sigma_A$ for every $\alpha$. Then $\operatorname{tr}_B(Q\rho_{AB}Q)\le m^2\sigma_A$ for $Q=\sum_\alpha Q^\alpha$. In particular, if $Q\rho_{AB}=\rho_{AB}$ ($Q$ resolves the identity on $\operatorname{supp}\rho_{AB}$), then $\rho_A\le m^2\sigma_A$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: ρ_AB an operator (nonnegative by the standing assumption of Section 5.1) → hypothesis ρ.PosSemidef; reason: the standing assumption; the proof uses ρ^{1/2}
--   - reading: {Q^α} resolves the identity on supp(ρ_AB) → (Σ_α Q^α) ρ = ρ; reason: Q acts as the identity on the support of ρ exactly when Qρ = ρ
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma B.1, p. 46 (PDF 46)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Lemma B.1, p. 46: "Let {Q^α}_{α∈[m]} be a family of Hermitian
operators on a Hilbert space A ⊗ B and suppose that tr_B(Q^α ρ_AB Q^α) ≤ σ_A, for any α ∈ [m].
Then tr_B(Qρ_AB Q) ≤ m²σ_A for Q := Σ_α Q^α. In particular, if {Q^α}_{α∈[m]} resolves the
identity on supp(ρ_AB) then ρ_A ≤ m²σ_A."
-/

namespace SampMinEnt

/-- Lemma B.1. If Hermitian `Q^α` on `A ⊗ B` (`α ∈ [m]`) satisfy `tr_B(Q^α ρ_AB Q^α) ≤ σ_A` for a
nonnegative `ρ_AB`, then `tr_B(Q ρ_AB Q) ≤ m² σ_A` for `Q = Σ_α Q^α`; in particular, if `Q`
resolves the identity on `supp(ρ_AB)` (`Q ρ_AB = ρ_AB`), then `ρ_A ≤ m² σ_A`. -/
theorem lemma_B_1 {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] {m : ℕ}
    (Q : Fin m → Matrix (a × b) (a × b) ℂ) (hQ : ∀ α, (Q α).IsHermitian)
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : ρ.PosSemidef) (σ : Matrix a a ℂ)
    (h : ∀ α, LoewnerLE (ptraceRight (Q α * ρ * Q α)) σ) :
    LoewnerLE (ptraceRight ((∑ α, Q α) * ρ * (∑ α, Q α))) (((m : ℂ) ^ 2) • σ) ∧
      ((∑ α, Q α) * ρ = ρ → LoewnerLE (ptraceRight ρ) (((m : ℂ) ^ 2) • σ)) := by sorry

end SampMinEnt
