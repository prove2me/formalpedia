-- Prove2me | Theorems.hex_cd.hex_26.Thm_CumulantFermion_lemma_4_11
-- name    : CumulantFermion.lemma_4_11
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:42:20.166665+00:00
-- url     : https://prove2.me/theorems/cd26c1a8-7413-5301-a213-dd16d15e890f
-- title:
--   Lemma 4.11 (corrected: diagonal blocks $G_{0^-}$, sign $(-1)^{\sum m(m+1)/2}$) — Wick's theorem $E(\{P_i,\tau_i\})=(-1)^{\sum_i m_{P_i}(m_{P_i}+1)/2}\det\hat G$
-- statement:
--   For a finite mode set $\Omega$, Hermitian $h$, $\beta\ge0$, $s\ge1$ terms $P_1..P_s$ with $m_{P_i}\ge1$ and pairwise distinct times $\tau_i\in[0,\beta]$: $E(\{P_i,\tau_i\}_{i\in[s]})=(-1)^{\sum_i m_{P_i}(m_{P_i}+1)/2}\det\hat G(\{P_i,\tau_i\})$, where $\hat G$ is the Green's function matrix (11) whose diagonal blocks are $G_{0^-}(P_i^-,P_i^+)$, with entries $g_{0^-}(P_i^-(k),P_i^+(l))=-((1+e^{\beta h})^{-1})_{P_i^-(k)P_i^+(l)}$.
--
--   Differences from the source:
--   - correction: E = (−1)^{Σ m_{P_i}(m_{P_i}−1)/2} det G with diagonal blocks G_0(P_i⁻, P_i⁺) → E = (−1)^{Σ m_{P_i}(m_{P_i}+1)/2} det Ĝ with diagonal blocks G_{0⁻}(P_i⁻, P_i⁺), entries −((1+e^{βh})^{−1})_{P_i⁻(k), P_i⁺(l)}; reason: printed formula false: s = 1, one mode a, h = (ε), ε ≠ 0, β > 0, P = ((a),(a)): E = ⟨ψ_a†ψ_a⟩₀ = 1/(1+e^{βε}) (Eq. (77)) but (−1)^0 g_0(a,a) = 1/(1+e^{−βε}); inside the normal-ordered Ψ_P the creators stand left of the annihilators, so the same-time contraction is −⟨ψ†ψ⟩₀ = g_{0⁻}; the corrected formula was checked against exact Fock-space traces for s ≤ 4, m ≤ 3 (MODERATION_NOTES.md)
--   - reading: times τ_i ∈ [0,β], time ordering T unspecified at ties → pairwise distinct τ_i ∈ [0,β] (Function.Injective τ); reason: T is ambiguous at equal times; the identity is used under integrals, where ties are a null set
--   - generalization: Ω = Λ × {↑,↓} for a finite lattice Λ ⊂ ℤ^d, N = |Ω| → any finite mode type Ω, N = Fintype.card Ω; reason: the statement uses no lattice structure; Ω = Λ × {↑,↓} is the special case
--   - encoding: fermionic Fock space with CAR operators ψ_a, ψ_a† on Ω → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2, the mode a placed at position Fintype.equivFin Ω a; reason: every ordering of the modes gives a unitarily equivalent CAR representation; traces, Gibbs expectations and Green's functions are unchanged
--   - encoding: block matrix (11) ordered by blocks → matrix indexed by slots Σ i, Fin m_{P_i} (rows: annihilators, columns: creators); reason: a simultaneous permutation of rows and columns does not change the determinant
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Lemma 4.11, p. 50

import Definitions.hex_af.hex_3d.Def_CumulantFermion_Green

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- **Lemma 4.11** (Wick's theorem), corrected. For terms `P_1, …, P_s` (`m_{P_i} ≥ 1`) and pairwise
distinct times `τ_i ∈ [0, β]`,
`E({P_i, τ_i}_{i∈[s]}) = (−1)^{Σ_i m_{P_i}(m_{P_i}+1)/2} det Ĝ({P_i, τ_i})`, where `Ĝ` is the matrix (11)
with diagonal blocks `G_{0⁻}` (entries `−((1 + e^{βh})^{−1})_{P_i⁻(k), P_i⁺(l)}`). The printed formula
`(−1)^{Σ m(m−1)/2} det G` with diagonal blocks `G_0` is false (one mode, `h = (ε)`, `ε ≠ 0`, `β > 0`,
`s = 1`, `P = ((a),(a))`) (arXiv:2512.12010v2, Lemma 4.11, p. 50; Eq. (13), p. 12). -/
theorem lemma_4_11 {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β) (s : ℕ) (hs : 1 ≤ s) (Q : Fin s → Term Ω) (hm : ∀ i, 1 ≤ (Q i).m)
    (τ : Fin s → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 β) (hinj : Function.Injective τ) :
    Emom β h Q τ Finset.univ =
      (-1 : ℂ) ^ (∑ i, (Q i).m * ((Q i).m + 1) / 2) * (bigGhat β h Q τ).det := by sorry

end CumulantFermion
