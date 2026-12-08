-- Prove2me | Theorems.hex_a2.hex_7f.Thm_FTQLPhases_theorem_5
-- name    : FTQLPhases.theorem_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T06:29:51.820848+00:00
-- url     : https://prove2.me/theorems/a27f04da-cd77-5fa5-8e88-fd1ae2779b72
-- title:
--   Theorem 5 — no-go: measurement-feedback circuits with terminal syndromes and range $O(\log\log n)$ are not fault tolerant against $(L_\lambda,M_\zeta)$
-- statement:
--   Let $\Lambda$ be a deterministic measurement-feedback circuit with $\Lambda(\rho_1)=\rho_2$, $\rho_2$ a ground state of a Hamiltonian of the form (63), such that $\Lambda,S_{\mathrm{meas}},S_0,T_0,B_S,\rho_1$ satisfy the properties of Section VII A with $v_q,v_s=O(1)$ and $w_q,w_s=O(\log\log n)$. Then $\Lambda:\{\rho_1\}\to\{\rho_2\}$ is not fault tolerant against local stochastic noise $(L_\lambda,M_\zeta)$, for any decoding map.
--
--   Differences from the source:
--   - encoding: systems of growing size n; ≈ is ‖·‖₁ = 1/Ω(poly(n)) (Eq. (1)) → families indexed by k with n_k = |V_k| qudits; f(k) ≤ C (n_k + 1)^(−c) for constants C, c > 0 and all k; reason: for real-valued quantities a bound for all k with a larger C is the same as a bound for all large n
--   - reading: gates may add unentangled qudits or trace out qudits (p. 3) → one register of qudit slots per system; added or traced-out qudits are idle slots in a fixed state, reset by local channels; noise acts on every slot; reason: keeps all maps on one Hilbert space per system; adding or discarding a qudit is a local reset channel on an idle slot
--   - reading: range-r gate: supported in a ball of radius ≤ r of a lattice in ℝ^D; z nearest neighbours, balls of ≤ γ(rt)^D sites → region of diameter ≤ r in the site graph (extended graph distance); lattice family with ≤ z neighbours per site and ≤ γR^D sites per ball of radius R ≥ 1; reason: Appendix D (Eq. (D6)) lets one layer spread a support by r; graph and Euclidean distances on a regular lattice agree up to constants absorbed in γ
--   - reading: QL circuit Λ = K^(b) ∘ C^(b) ∘ … ∘ K^(1) ∘ C^(1) (Eq. (6)); deterministic w.r.t. Σ and a subsystem A (Eq. (5)) → blocks K^(a) ∘ C^(a) whose last K may be absent; an empty C^(a) carries its one noise layer N_1 (Eq. (19) with ℓ = 0); the identity has no blocks; the subsystem A of Eq. (5) is existentially chosen; reason: Eq. (6) does not say how an LC circuit is a QL circuit; Eq. (19) at ℓ = 0 and p. 9 (identity) fix the noise locations
--   - reading: Definition 8: for all τ < τ⋆, ζ < ζ⋆; η continuous with η(0,0) = 0 → τ ∈ (0, τ⋆), ζ ∈ [0, ζ⋆); η continuous on [0, τ⋆) × [0, ζ⋆) with η(0,0) = 0 and η ≥ 0 there; one recovery channel R₂ per (τ, ζ); reason: noise classes are indexed by τ ∈ (0,1) (Definition 5) and η(τ, ζ) is a noise strength (strengths lie in [0, 1), p. 6); ζ = 0 is noiseless measurement; R₂ precedes "for all N" as in property 2
--   - reading: properties of Section VII A → IsNoGoFamily: (a)-(c), (64)-(66) and properties 1-3 with S_meas a family with repetitions, valid syndromes Π^S_σ ≠ 0, terminal syndromes valid; reason: validity as in Section VI A; property 2 is vacuous for an invalid σ⋆, and the proof uses that σ⋆ is valid
--   - encoding: w_q, w_s = O(log log(n)) → w_q, w_s ≤ C log log(n + 3); reason: log log(n + 3) is positive for all n and differs from log log n by a vanishing amount
--   - generalization: Λ is not fault tolerant (given the decoding map of Σ₂) → not fault tolerant for every decoding map D₂ into any logical space; reason: the proof refutes property 1 of Definition 8, which does not involve D₂; the paper's case is one choice of D₂
-- source:
--   C. V. Coane, S. Gu, A. Kubica, Fault Tolerant Quantum Phases of Matter, arXiv:2609.39879v1, Theorem 5, p. 21 (proof on pp. 21-22)

import Mathlib
import Definitions.hex_10.hex_a3.Def_FTQLPhases_Basic
import Definitions.hex_4e.hex_74.Def_FTQLPhases_Lattice
import Definitions.hex_cb.hex_0a.Def_FTQLPhases_Noise
import Definitions.hex_21.hex_28.Def_FTQLPhases_Circuits
import Definitions.hex_ff.hex_02.Def_FTQLPhases_Phases
import Definitions.hex_53.hex_0e.Def_FTQLPhases_NoGo

/-!
Coane, Gu, Kubica, arXiv:2609.39879v1, Theorem 5, p. 21.
The data of Section VII A for a family (`IsNoGoFamily`); the circuit `Λ` is the QL circuit `K ∘ C`
with `C` empty (Eq. (6)); `Λ(ρ₁) = ρ₂` by Eq. (66). Conclusion: `Λ : {ρ₁} → {ρ₂}` is not fault
tolerant against `(L_λ, M_ζ)`, for every decoding map `D₂` (generalization: the proof refutes
property 1 of Definition 8, which does not involve `D₂`).
-/

open Matrix

namespace FTQLPhases

/-- **Theorem 5.** A deterministic measurement-feedback circuit with the properties of Section
VII A, `v_q, v_s = O(1)` and `w_q, w_s = O(log log n)`, is not fault tolerant against local
stochastic noise `(L_λ, M_ζ)`. -/
theorem theorem_5 {V : ℕ → Type} [∀ k, Fintype (V k)] [∀ k, DecidableEq (V k)] {d : ℕ} [NeZero d] (hd : 2 ≤ d)
    (G : ∀ k, SimpleGraph (V k)) (D z : ℕ) (γ : ℝ) (hlat : IsLatticeFamily G D z γ)
    (X : ∀ k, NoGoData (V k) d) (K : ∀ k, MFCircuit (V k) d) (ρ₁ ρ₂ : ∀ k, Op (V k) d)
    (h : IsNoGoFamily G X K ρ₁ ρ₂) {Lg : Type} [Fintype Lg] [DecidableEq Lg]
    (D₂ : ∀ k, SupOp (Cfg (V k) d) Lg) :
    ¬ IsFaultTolerant (fun k => QLCircuit.ofMF (K k)) (singletonFam ρ₁) (singletonFam ρ₂) D₂
      (fun τ k => LocStoch (V := V k) (d := d) τ) := by sorry

end FTQLPhases
