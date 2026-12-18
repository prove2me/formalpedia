-- Prove2me | Theorems.hex_57.hex_97.Thm_FTQLPhases_lemma_1
-- name    : FTQLPhases.lemma_1
-- status  : Disproved
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:49.229343+00:00
-- url     : https://prove2.me/theorems/5797b423-b1f3-5c49-8997-81b21aeafc9e
-- title:
--   Lemma 1 — the composition of fault tolerant circuits is fault tolerant (corrected: $\Lambda_2$ has at least one noise layer for all but finitely many system sizes)
-- statement:
--   Let $N_\tau$ be a parametrized class. If $\Lambda_1:\Sigma_1\to\Sigma_2$ and $\Lambda_2:\Sigma_2\to\Sigma_3$ are both fault tolerant, given $D_2$ and $D_3$, against $(N_\tau,M_\zeta)$, with the same critical strengths $\tau^\star,\zeta^\star$ and residual strengths $\eta_1,\eta_2$, then $\Lambda_2\circ\Lambda_1:\Sigma_1\to\Sigma_3$ is fault tolerant, given $D_3$, against $(N_\tau,M_\zeta)$, with critical strengths $\tau',\zeta'$ satisfying $\zeta'\le\zeta^\star$ and $\tau+\eta_1(\tau,\zeta)<\tau^\star$ for all $\tau<\tau'$, $\zeta<\zeta'$. Here $\Lambda_2$ is required to have at least one block (hence at least one layer of qudit noise) for all but finitely many members of the family.
--
--   Differences from the source:
--   - encoding: systems of growing size n; ≈ is ‖·‖₁ = 1/Ω(poly(n)) (Eq. (1)) → families indexed by k with n_k = |V_k| qudits; f(k) ≤ C (n_k + 1)^(−c) for constants C, c > 0 and all k; reason: for real-valued quantities a bound for all k with a larger C is the same as a bound for all large n
--   - reading: "for all ρ ∈ Σ, X(ρ) ≈ Y(ρ)" → one pair of decay constants for all ρ ∈ Σ(n) (the sup form of Definition 7); reason: with state-dependent constants the statement says nothing about the family of sets; Definition 7 writes the sup explicitly
--   - reading: QL circuit Λ = K^(b) ∘ C^(b) ∘ … ∘ K^(1) ∘ C^(1) (Eq. (6)); deterministic w.r.t. Σ and a subsystem A (Eq. (5)) → blocks K^(a) ∘ C^(a) whose last K may be absent; an empty C^(a) carries its one noise layer N_1 (Eq. (19) with ℓ = 0); the identity has no blocks; the subsystem A of Eq. (5) is existentially chosen; reason: Eq. (6) does not say how an LC circuit is a QL circuit; Eq. (19) at ℓ = 0 and p. 9 (identity) fix the noise locations
--   - reading: Definition 8: for all τ < τ⋆, ζ < ζ⋆; η continuous with η(0,0) = 0 → τ ∈ (0, τ⋆), ζ ∈ [0, ζ⋆); η continuous on [0, τ⋆) × [0, ζ⋆) with η(0,0) = 0 and η ≥ 0 there; one recovery channel R₂ per (τ, ζ); reason: noise classes are indexed by τ ∈ (0,1) (Definition 5) and η(τ, ζ) is a noise strength (strengths lie in [0, 1), p. 6); ζ = 0 is noiseless measurement; R₂ precedes "for all N" as in property 2
--   - reading: Definition 5 properties 1 and 3, for all κ ≤ τ N_κ ⊆ N_τ, and N_τ1 ∘ N_τ2 ⊆ N_τ1+τ2 for τ1, τ2 > 0 → property 1 for 0 ≤ κ ≤ τ < 1; property 3 for τ1, τ2 > 0 with τ1 + τ2 < 1; reason: noise strengths lie in [0, 1) (p. 6; the proof of Proposition 2 uses 0 ≤ κ ≤ τ); Definition 5 indexes classes by τ ∈ (0,1)
--   - reading: "with modified critical noise strengths inferred from ζ < ζ⋆ and τ + η₁ < τ⋆" → ∃ τ′, ζ′ > 0 and η with ζ′ ≤ ζ⋆ and τ + η₁(τ, ζ) < τ⋆ for all τ ∈ (0, τ′), ζ ∈ [0, ζ′), and Λ₂ ∘ Λ₁ fault tolerant with (τ′, ζ′, η); reason: makes the inferred strengths explicit; such τ′, ζ′ exist since η₁ is continuous with η₁(0,0) = 0
--   - correction: Λ₂ any fault tolerant QL circuit (including the identity circuit with zero layers, p. 9) → Λ₂ has at least one block, hence a first qudit-noise layer, for all but finitely many k; reason: the proof (Eq. (B7), p. 27) absorbs the residual noise Ñ₁ into the first qudit-noise layer of Λ₂; with Λ₂ = I (no noise locations, p. 9) the claim fails: Σ₁ = Σ₂ = Σ₃ = {σ ⊗ |0…0⟩⟨0…0| : σ a state of qubit q₀}, D₂ = trace map onto a fixed logical state, D₃ = reduced state of q₀, Λ₁ = one layer of identity gates, Λ₂ = I; both are fault tolerant against L_τ (residuals N₂∘N₁ ∈ L_{2τ} with D₂ constant; Λ₂ with Ñ = id), but Λ₂ ∘ Λ₁ = Λ₁ given D₃ is not (depolarizing q₀ with probability τ is in L_τ and no recovery undoes it); excluded: families whose Λ₂ is the identity circuit (no layers) for infinitely many k; finitely many such k only change constants (DISPROOF.md)
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Lemma 1, p. 8 (proof in Appendix B, p. 27)

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_21.hex_28.Def_FTQLPhases_Circuits
import Definitions.hex_ff.hex_02.Def_FTQLPhases_Phases

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Lemma 1, p. 8 (proof in Appendix B, p. 27).
`𝒩` is any parametrized class (Definition 5). "Minimum critical noise strengths `τ⋆, ζ⋆` for both
channels": both circuits satisfy Definition 8 with the same `τ⋆, ζ⋆`. The conclusion gives
critical strengths `τ', ζ'` for `Λ₂ ∘ Λ₁` with `ζ' ≤ ζ⋆` and `τ + η₁(τ, ζ) < τ⋆` for all
`τ < τ'`, `ζ < ζ'` (the "modified critical noise strengths inferred from `ζ < ζ⋆` and
`τ + η₁ < τ⋆`").

**Correction.** `Λ₂` is required to have at least one block (`0 < b`), i.e. at least one
qudit-noise layer into which the residual noise of `Λ₁` is absorbed (the proof, Eq. (B7), p. 27).
As printed the lemma fails when `Λ₂` is the identity circuit with no layers (p. 9): then
`Λ₂ ∘ Λ₁ = Λ₁`, and `Λ₁` can be fault tolerant given `D₂` but not given `D₃` (see `DISPROOF.md`).
-/

open Matrix

namespace FTQLPhases

/-- **Lemma 1** (corrected: `Λ₂` has at least one block for all but finitely many `k`). The composition of fault tolerant
circuits is fault tolerant. -/
theorem lemma_1 {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d] {Lg : Type} [Fintype Lg] [DecidableEq Lg]
    (S₁ S₂ S₃ : ∀ k, Set (Op (V k) d)) (hS₁ : IsConvexStates S₁) (hS₂ : IsConvexStates S₂)
    (hS₃ : IsConvexStates S₃) (D₂ D₃ : ∀ k, SupOp (Cfg (V k) d) Lg) (hD₂ : IsDecoding D₂)
    (hD₃ : IsDecoding D₃) (𝒩 : ℝ → ∀ k, Set (SupOp (Cfg (V k) d) (Cfg (V k) d)))
    (h𝒩 : IsParametrizedClass 𝒩) (Λ₁ Λ₂ : ∀ k, QLCircuit (V k) d)
    (hm₁ : MapsTo (fun k => (Λ₁ k).apply) S₁ S₂) (hm₂ : MapsTo (fun k => (Λ₂ k).apply) S₂ S₃)
    (τs ζs : ℝ) (η₁ η₂ : ℝ → ℝ → ℝ) (hc₁ : IsCritData τs ζs η₁) (hc₂ : IsCritData τs ζs η₂)
    (hFT₁ : IsFTWith Λ₁ S₁ S₂ D₂ 𝒩 τs ζs η₁) (hFT₂ : IsFTWith Λ₂ S₂ S₃ D₃ 𝒩 τs ζs η₂)
    (hne₂ : ∀ᶠ k in Filter.atTop, 0 < (Λ₂ k).b) :
    ∃ (τs' ζs' : ℝ) (η : ℝ → ℝ → ℝ), IsCritData τs' ζs' η ∧ ζs' ≤ ζs ∧
      (∀ τ ζ : ℝ, 0 < τ → τ < τs' → 0 ≤ ζ → ζ < ζs' → τ + η₁ τ ζ < τs) ∧
      IsFTWith (fun k => (Λ₂ k).comp (Λ₁ k)) S₁ S₃ D₃ 𝒩 τs' ζs' η := by sorry

end FTQLPhases
