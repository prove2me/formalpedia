-- Prove2me | Theorems.hex_94.hex_18.Thm_FTQLPhases_lemma_2
-- name    : FTQLPhases.lemma_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:35.621584+00:00
-- url     : https://prove2.me/theorems/9418d189-47a0-51a9-883c-a1ecaeb14e96
-- title:
--   Lemma 2 — a convex set FTQL-equivalent to a set it is not identity-connected to is stable (corrected: the forward circuit is not the identity circuit)
-- statement:
--   Let $\Sigma_1$ be a convex set of states with decoding map $D_1$. If $\Sigma_1\sim\Sigma_2$ (Definition 9, w.r.t. some $D_2$ and some parametrized class $(N_\tau,M_\zeta)$) but $I:\Sigma_1\not\to\Sigma_2$ (the identity does not map $\Sigma_1$ into $\Sigma_2$), then $\Sigma_1$ is stable (Definition 10). Here the equivalence $\Sigma_1\sim\Sigma_2$ is required to be witnessed by circuits whose forward circuit $\Lambda_1:\Sigma_1\to\Sigma_2$ has at least one block (so noise can be inserted in it) for all but finitely many members of the family.
--
--   Differences from the source:
--   - encoding: systems of growing size n; ≈ is ‖·‖₁ = 1/Ω(poly(n)) (Eq. (1)) → families indexed by k with n_k = |V_k| qudits; f(k) ≤ C (n_k + 1)^(−c) for constants C, c > 0 and all k; reason: for real-valued quantities a bound for all k with a larger C is the same as a bound for all large n
--   - reading: "for all ρ ∈ Σ, X(ρ) ≈ Y(ρ)" → one pair of decay constants for all ρ ∈ Σ(n) (the sup form of Definition 7); reason: with state-dependent constants the statement says nothing about the family of sets; Definition 7 writes the sup explicitly
--   - reading: gates may add unentangled qudits or trace out qudits (p. 3) → one register of qudit slots per system; added or traced-out qudits are idle slots in a fixed state, reset by local channels; noise acts on every slot; reason: keeps all maps on one Hilbert space per system; adding or discarding a qudit is a local reset channel on an idle slot
--   - reading: QL circuit Λ = K^(b) ∘ C^(b) ∘ … ∘ K^(1) ∘ C^(1) (Eq. (6)); deterministic w.r.t. Σ and a subsystem A (Eq. (5)) → blocks K^(a) ∘ C^(a) whose last K may be absent; an empty C^(a) carries its one noise layer N_1 (Eq. (19) with ℓ = 0); the identity has no blocks; the subsystem A of Eq. (5) is existentially chosen; reason: Eq. (6) does not say how an LC circuit is a QL circuit; Eq. (19) at ℓ = 0 and p. 9 (identity) fix the noise locations
--   - reading: Definition 8: for all τ < τ⋆, ζ < ζ⋆; η continuous with η(0,0) = 0 → τ ∈ (0, τ⋆), ζ ∈ [0, ζ⋆); η continuous on [0, τ⋆) × [0, ζ⋆) with η(0,0) = 0 and η ≥ 0 there; one recovery channel R₂ per (τ, ζ); reason: noise classes are indexed by τ ∈ (0,1) (Definition 5) and η(τ, ζ) is a noise strength (strengths lie in [0, 1), p. 6); ζ = 0 is noiseless measurement; R₂ precedes "for all N" as in property 2
--   - reading: Definition 5 properties 1 and 3, for all κ ≤ τ N_κ ⊆ N_τ, and N_τ1 ∘ N_τ2 ⊆ N_τ1+τ2 for τ1, τ2 > 0 → property 1 for 0 ≤ κ ≤ τ < 1; property 3 for τ1, τ2 > 0 with τ1 + τ2 < 1; reason: noise strengths lie in [0, 1) (p. 6; the proof of Proposition 2 uses 0 ≤ κ ≤ τ); Definition 5 indexes classes by τ ∈ (0,1)
--   - correction: Σ₁ ∼ Σ₂ (Definition 9) with I : Σ₁ ↛ Σ₂ → Σ₁ ∼ Σ₂ witnessed by circuits (Λ₁, Λ₂) as in Definition 9 with Λ₁ having at least one block for all but finitely many k; reason: the proof (p. 9) uses "Λ₁ ≠ I cannot be the identity channel, therefore noise can be inserted in Λ₁"; for a family this fails when Λ₁ is the identity circuit (zero layers, p. 9) on infinitely many sizes, and then the lemma is false: for even k take Σ₁ = Σ₂ = {σ ⊗ |0…0⟩⟨0…0| : σ a state of qubit q₀}, D₁ = D₂ = reduced state of q₀, Λ₁ = Λ₂ = I; for odd k take Σ₁ = {|0…0⟩⟨0…0|}, Σ₂ = {|1…1⟩⟨1…1|}, D₁ = D₂ = trace map onto |0⟩⟨0|, Λ₁ = Λ₂ = one layer of single-qubit X gates; with N_τ = L_τ both circuits are fault tolerant (η(τ, ζ) = 2τ, τ⋆ = 1/4), so Σ₁ ∼ Σ₂, and I : Σ₁ ↛ Σ₂ (trace distance 2 at odd k), but Σ₁ is not stable (at even k the channel (1 − λ)id + λ·(reset q₀ to |1⟩) ∈ L_λ moves D₁(ρ) by 2λ for every recovery channel); excluded: equivalences all of whose witnessing forward circuits are the identity circuit on infinitely many sizes (DISPROOF.md)
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Lemma 2, p. 9

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_21.hex_28.Def_FTQLPhases_Circuits
import Definitions.hex_ff.hex_02.Def_FTQLPhases_Phases

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Lemma 2, p. 9.
`I : Σ₁ ↛ Σ₂` is the negation of `I : Σ₁ → Σ₂` (Definition 3's mapping relation for the identity).
`Σ₁ ∼ Σ₂` w.r.t. some decoding map `D₂` and some class `(𝒩_τ, M_ζ)` of Definition 5, written out
as in `FTQLEquiv` (Definition 9) so that the forward circuit `Λ₁` can be required to be nonempty
for all but finitely many system sizes. Correction: the proof (p. 9) uses that `Λ₁ ≠ I`, so that
noise can be inserted in `Λ₁`; a family whose `Λ₁` is the identity circuit on infinitely many
sizes refutes the printed lemma (DISPROOF.md).
-/

open Matrix

namespace FTQLPhases

/-- **Lemma 2** (corrected: the circuit `Λ₁ : Σ₁ → Σ₂` witnessing `Σ₁ ∼ Σ₂` has at least one
block for all but finitely many `k`). If `Σ₁ ∼ Σ₂` but `I : Σ₁ ↛ Σ₂`, then `Σ₁` (with `D₁`) is
stable. -/
theorem lemma_2 {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d] {Lg : Type} [Fintype Lg] [DecidableEq Lg]
    (G : ∀ k, SimpleGraph (V k)) (S₁ S₂ : ∀ k, Set (Op (V k) d)) (hS₁ : IsConvexStates S₁)
    (hS₂ : IsConvexStates S₂) (D₁ D₂ : ∀ k, SupOp (Cfg (V k) d) Lg) (hD₁ : IsDecoding D₁)
    (hD₂ : IsDecoding D₂) (𝒩 : ℝ → ∀ k, Set (SupOp (Cfg (V k) d) (Cfg (V k) d)))
    (h𝒩 : IsParametrizedClass 𝒩)
    (hequiv : ∃ (Λ₁ Λ₂ : ∀ k, QLCircuit (V k) d) (r₁ ℓ₁ r₂ ℓ₂ : ℕ → ℕ),
      IsQLCircuit G Λ₁ r₁ ℓ₁ S₁ ∧ IsQLCircuit G Λ₂ r₂ ℓ₂ S₂ ∧
      PolylogBounded (famSize V) (fun k => (r₁ k * ℓ₁ k : ℕ)) ∧
      PolylogBounded (famSize V) (fun k => (r₂ k * ℓ₂ k : ℕ)) ∧
      MapsTo (fun k => (Λ₁ k).apply) S₁ S₂ ∧ MapsTo (fun k => (Λ₂ k).apply) S₂ S₁ ∧
      ReverseEachOther (fun k => (Λ₁ k).apply) (fun k => (Λ₂ k).apply) S₁ S₂ D₁ D₂ ∧
      IsFaultTolerant Λ₁ S₁ S₂ D₂ 𝒩 ∧ IsFaultTolerant Λ₂ S₂ S₁ D₁ 𝒩 ∧
      ∀ᶠ k in Filter.atTop, 0 < (Λ₁ k).b)
    (hnot : ¬ MapsTo (fun k => (id : SupOp (Cfg (V k) d) (Cfg (V k) d))) S₁ S₂) :
    IsStable S₁ D₁ := by sorry

end FTQLPhases
