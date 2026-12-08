-- Prove2me | Theorems.hex_77.hex_35.Thm_FTQLPhases_theorem_3
-- name    : FTQLPhases.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:52.422567+00:00
-- url     : https://prove2.me/theorems/7735d1f7-9fda-50b9-8845-76c51cba4b0e
-- title:
--   Theorem 3 — single-shot QEC: $\Lambda_{EC}:\Sigma_V\to\Sigma_V$ is fault tolerant against $(N^{\mathrm{exc}}_{\tau,\epsilon},M_\zeta)$
-- statement:
--   Let a qudit stabilizer code family $V$ ($d\ge2$) on a lattice family, with all generators measured, and corrections, excitation graph and syndrome correction satisfy the properties of Section VI B and Appendix F 1, and let $\Lambda_{EC}$ be a finite-depth QL circuit that measures each generator once and applies $R_{s+\hat\mu(s)}$ for the observed syndrome $s$. Let $D_V$ be an isometric decoding map and $\epsilon=1/\Omega(\mathrm{poly}(n))$. Then $\Lambda_{EC}:\Sigma_V\to\Sigma_V$ is fault tolerant (Definition 8, given $D_V$) against $(N^{\mathrm{exc}}_{\tau,\epsilon},M_\zeta)$, with critical strengths independent of $n$.
--
--   Differences from the source:
--   - encoding: systems of growing size n; ≈ is ‖·‖₁ = 1/Ω(poly(n)) (Eq. (1)) → families indexed by k with n_k = |V_k| qudits; f(k) ≤ C (n_k + 1)^(−c) for constants C, c > 0 and all k; reason: for real-valued quantities a bound for all k with a larger C is the same as a bound for all large n
--   - reading: "for all ρ ∈ Σ, X(ρ) ≈ Y(ρ)" → one pair of decay constants for all ρ ∈ Σ(n) (the sup form of Definition 7); reason: with state-dependent constants the statement says nothing about the family of sets; Definition 7 writes the sup explicitly
--   - reading: gates may add unentangled qudits or trace out qudits (p. 3) → one register of qudit slots per system; added or traced-out qudits are idle slots in a fixed state, reset by local channels; noise acts on every slot; reason: keeps all maps on one Hilbert space per system; adding or discarding a qudit is a local reset channel on an idle slot
--   - reading: range-r gate: supported in a ball of radius ≤ r of a lattice in ℝ^D; z nearest neighbours, balls of ≤ γ(rt)^D sites → region of diameter ≤ r in the site graph (extended graph distance); lattice family with ≤ z neighbours per site and ≤ γR^D sites per ball of radius R ≥ 1; reason: Appendix D (Eq. (D6)) lets one layer spread a support by r; graph and Euclidean distances on a regular lattice agree up to constants absorbed in γ
--   - reading: QL circuit Λ = K^(b) ∘ C^(b) ∘ … ∘ K^(1) ∘ C^(1) (Eq. (6)); deterministic w.r.t. Σ and a subsystem A (Eq. (5)) → blocks K^(a) ∘ C^(a) whose last K may be absent; an empty C^(a) carries its one noise layer N_1 (Eq. (19) with ℓ = 0); the identity has no blocks; the subsystem A of Eq. (5) is existentially chosen; reason: Eq. (6) does not say how an LC circuit is a QL circuit; Eq. (19) at ℓ = 0 and p. 9 (identity) fix the noise locations
--   - reading: Definition 8: for all τ < τ⋆, ζ < ζ⋆; η continuous with η(0,0) = 0 → τ ∈ (0, τ⋆), ζ ∈ [0, ζ⋆); η continuous on [0, τ⋆) × [0, ζ⋆) with η(0,0) = 0 and η ≥ 0 there; one recovery channel R₂ per (τ, ζ); reason: noise classes are indexed by τ ∈ (0,1) (Definition 5) and η(τ, ζ) is a noise strength (strengths lie in [0, 1), p. 6); ζ = 0 is noiseless measurement; R₂ precedes "for all N" as in property 2
--   - reading: "a code V and a circuit Λ_EC satisfying the above properties" (Section VI B, Appendix F 1) → IsSingleShot (all listed properties with uniform constants; property 3 for connected supports on Θ; corrections up to phase; valid syndromes Π_σ ≠ 0) and any finite-depth circuit implementing Eq. (F10) as K ∘ C with C empty; reason: makes the properties and the circuit explicit; the measurement schedule is arbitrary (measurement layers carry no qudit noise)
--   - reading: decoding map of Σ_V → any isometric decoding map D_V (Section IV A); reason: the code space is decoded isometrically
--   - encoding: ϵ = 1/Ω(poly(n)) → a function ϵ(k) with ϵ(k) ≤ C(n_k + 1)^(−c); reason: the class N^exc is taken with ϵ = ϵ(k) on the k-th system
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Theorem 3, p. 19 (proof in Appendix F 3)

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_4e.hex_74.Def_FTQLPhases_Lattice
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_21.hex_28.Def_FTQLPhases_Circuits
import Definitions.hex_ff.hex_02.Def_FTQLPhases_Phases
import Definitions.hex_da.hex_39.Def_FTQLPhases_Stabilizer
import Definitions.hex_c2.hex_cb.Def_FTQLPhases_SingleShot

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Theorem 3, p. 19 (proof in Appendix F 3).
All generators are measured (`sel` a bijection); the code family satisfies the properties of
Section VI B and Appendix F 1 on a lattice family; `Λ_EC` is any finite-depth measurement-feedback
circuit implementing Eq. (F10) (as the QL circuit `K ∘ C` with `C` empty, Eq. (6)); `D_V` is an
isometric decoding map; `ϵ = 1/Ω(poly(n))`. Conclusion: Definition 8 against
`(N^exc_{τ,ϵ}, M_ζ)` (with constants `τ⋆, ζ⋆` independent of `n`, not a `ζ`-dependent threshold).
-/

open Matrix

namespace FTQLPhases

/-- **Theorem 3.** `Λ_EC : Σ_V → Σ_V` is fault tolerant against `(N^exc_{τ,ϵ}, M_ζ)` for
`ϵ = 1/Ω(poly(n))`. -/
theorem theorem_3 {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d] (hd : 2 ≤ d) {Lg : Type} [Fintype Lg] [DecidableEq Lg]
    (G : ∀ k, SimpleGraph (V k)) (D z : ℕ) (γ : ℝ) (hlat : IsLatticeFamily G D z γ)
    (Cd : ∀ k, StabCode (V k) d) (S : ∀ k, SSData (V k) d (Cd k))
    (hsel : ∀ k, Function.Bijective (S k).sel) (hSS : IsSingleShot G Cd S (fun _ _ => True))
    (K : ∀ k, MFCircuit (V k) d) (hK : ∀ k, IsECCircuit (G k) (S k) (K k))
    (hfin : ∃ r : ℕ → ℕ, (∀ k, (K k).IsRange (G k) (r k)) ∧
      UnifBounded (fun k => ((r k * (QLCircuit.ofMF (K k)).depth : ℕ) : ℝ)))
    (DV : ∀ k, SupOp (Cfg (V k) d) Lg) (hDV : IsDecoding DV)
    (hiso : ∀ k, IsIsometricOn (DV k) (Cd k).codeStates)
    (ϵ : ℕ → ℝ) (hϵ : PolySmall (famSize V) ϵ) :
    IsFaultTolerant (fun k => QLCircuit.ofMF (K k)) (fun k => (Cd k).codeStates)
      (fun k => (Cd k).codeStates) DV (fun τ k => (Cd k).NExc (S k).sel (S k).corr τ (ϵ k)) := by sorry

end FTQLPhases
