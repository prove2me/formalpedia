-- Prove2me | Theorems.hex_8b.hex_ec.Thm_FTQLPhases_corollary_1
-- name    : FTQLPhases.corollary_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:01.194955+00:00
-- url     : https://prove2.me/theorems/8beca4bb-ad00-5dee-86ac-879f33c71312
-- title:
--   Corollary 1 — LDPC code spaces with polynomial distance are not FTQL-equivalent to trivial convex sets
-- statement:
--   Let $\Sigma_V$ be the code space of an LDPC qudit stabilizer code family with $d_V=\Omega(n^a)$, $a>0$, and isometric decoding map $D_V$, and let $\Sigma$ be FTQL trivial with decoding map $D$ distinguishing two states of $\Sigma$. Then $\Sigma_V$ and $\Sigma$ are not in the same FTQL phase, w.r.t. any parametrized class $(N_\tau,M_\zeta)$.
--
--   Differences from the source:
--   - encoding: systems of growing size n; ≈ is ‖·‖₁ = 1/Ω(poly(n)) (Eq. (1)) → families indexed by k with n_k = |V_k| qudits; f(k) ≤ C (n_k + 1)^(−c) for constants C, c > 0 and all k; reason: for real-valued quantities a bound for all k with a larger C is the same as a bound for all large n
--   - reading: "for all ρ ∈ Σ, X(ρ) ≈ Y(ρ)" → one pair of decay constants for all ρ ∈ Σ(n) (the sup form of Definition 7); reason: with state-dependent constants the statement says nothing about the family of sets; Definition 7 writes the sup explicitly
--   - reading: QL circuit Λ = K^(b) ∘ C^(b) ∘ … ∘ K^(1) ∘ C^(1) (Eq. (6)); deterministic w.r.t. Σ and a subsystem A (Eq. (5)) → blocks K^(a) ∘ C^(a) whose last K may be absent; an empty C^(a) carries its one noise layer N_1 (Eq. (19) with ℓ = 0); the identity has no blocks; the subsystem A of Eq. (5) is existentially chosen; reason: Eq. (6) does not say how an LC circuit is a QL circuit; Eq. (19) at ℓ = 0 and p. 9 (identity) fix the noise locations
--   - reading: Definition 8: for all τ < τ⋆, ζ < ζ⋆; η continuous with η(0,0) = 0 → τ ∈ (0, τ⋆), ζ ∈ [0, ζ⋆); η continuous on [0, τ⋆) × [0, ζ⋆) with η(0,0) = 0 and η ≥ 0 there; one recovery channel R₂ per (τ, ζ); reason: noise classes are indexed by τ ∈ (0,1) (Definition 5) and η(τ, ζ) is a noise strength (strengths lie in [0, 1), p. 6); ζ = 0 is noiseless measurement; R₂ precedes "for all N" as in property 2
--   - reading: Definition 5 properties 1 and 3, for all κ ≤ τ N_κ ⊆ N_τ, and N_τ1 ∘ N_τ2 ⊆ N_τ1+τ2 for τ1, τ2 > 0 → property 1 for 0 ≤ κ ≤ τ < 1; property 3 for τ1, τ2 > 0 with τ1 + τ2 < 1; reason: noise strengths lie in [0, 1) (p. 6; the proof of Proposition 2 uses 0 ≤ κ ≤ τ); Definition 5 indexes classes by τ ∈ (0,1)
--   - reading: "not in the same FTQL phase" → ¬(Σ_V ∼ Σ) for every parametrized class (N_τ, M_ζ) and every site graph measuring circuit ranges; reason: the corollary names no class; Lemmas 2-4 hold for every class of Definition 5
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Corollary 1, p. 11 (no separate proof ("an immediate corollary to Lemmas 2, 3, and 4"))

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_21.hex_28.Def_FTQLPhases_Circuits
import Definitions.hex_ff.hex_02.Def_FTQLPhases_Phases
import Definitions.hex_da.hex_39.Def_FTQLPhases_Stabilizer

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Corollary 1, p. 11 ("an immediate corollary to Lemmas 2, 3,
and 4"; no separate proof). Stated for every class `(𝒩_τ, M_ζ)` of Definition 5, every site graph
used to measure circuit ranges, and decoding maps into a common logical space.
-/

open Matrix

namespace FTQLPhases

/-- **Corollary 1.** The code space of an LDPC qudit stabilizer code with `d_V = Ω(n^a)` and
isometric decoding map is not in the same FTQL phase as an FTQL trivial convex set whose decoding
map distinguishes two of its states. -/
theorem corollary_1 {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d] (hd : 2 ≤ d) {Lg : Type} [Fintype Lg] [DecidableEq Lg]
    (G : ∀ k, SimpleGraph (V k)) (Cd : ∀ k, StabCode (V k) d) (hstab : ∀ k, (Cd k).IsStabilizer)
    (vq vs : ℕ) (hldpc : ∀ k, (Cd k).IsLDPC vq vs) (c a : ℝ) (hc : 0 < c) (ha : 0 < a)
    (hdist : ∀ k, ((c * (famSize V k : ℝ) ^ a : ℝ) : EReal) ≤ (((Cd k).distance : ℕ∞) : EReal))
    (DV : ∀ k, SupOp (Cfg (V k) d) Lg) (hDV : IsDecoding DV)
    (hiso : ∀ k, IsIsometricOn (DV k) (Cd k).codeStates)
    (S : ∀ k, Set (Op (V k) d)) (hS : IsConvexStates S) (htriv : IsFTQLTrivial S)
    (D : ∀ k, SupOp (Cfg (V k) d) Lg) (hD : IsDecoding D) (ρ₁ ρ₂ : ∀ k, Op (V k) d)
    (h₁ : ∀ k, ρ₁ k ∈ S k) (h₂ : ∀ k, ρ₂ k ∈ S k)
    (hdistinct : ¬ PolySmall (famSize V) (fun k => trDist (D k (ρ₁ k)) (D k (ρ₂ k))))
    (𝒩 : ℝ → ∀ k, Set (SupOp (Cfg (V k) d) (Cfg (V k) d))) (h𝒩 : IsParametrizedClass 𝒩) :
    ¬ FTQLEquiv G (fun k => (Cd k).codeStates) S DV D 𝒩 := by sorry

end FTQLPhases
