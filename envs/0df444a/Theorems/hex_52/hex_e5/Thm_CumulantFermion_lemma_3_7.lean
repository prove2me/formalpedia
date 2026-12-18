-- Prove2me | Theorems.hex_52.hex_e5.Thm_CumulantFermion_lemma_3_7
-- name    : CumulantFermion.lemma_3_7
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:45:07.309927+00:00
-- url     : https://prove2.me/theorems/52e569da-889c-5669-9cab-507fc0443b9c
-- title:
--   Lemma 3.7 (corrected: exponent $s-1$ in (25); distinct indices) — tree sums $\le(ML_VL_g)^{s-1}$ for fixed $P_1$ and $\le N(ML_VL_g)^s$
-- statement:
--   Under the hypotheses of Lemma 3.6, for every $s\ge1$, tree $T$ on $[s]$ and $\tau\in[0,\beta]^s$: (25) for every fixed $P_1\in\mathcal P$, $\sum_{P_2..P_s}|v_{P_2}\cdots v_{P_s}|\prod_{(i,j)\in T}M_{\tau_i,\tau_j}(P_i,P_j)\le(ML_VL_g)^{s-1}$; (26) $\sum_{P_1..P_s}|v_{P_1}\cdots v_{P_s}|\prod_{(i,j)\in T}M_{\tau_i,\tau_j}(P_i,P_j)\le N(ML_VL_g)^s$, $N=|\Omega|$.
--
--   Differences from the source:
--   - correction: (25) with right side (M L_V L_g)^s → (25) with right side (M L_V L_g)^{s−1}; reason: the proof iterates Lemma 3.6 for i = 2..s (s − 1 factors) and the proof of Lemma 3.11 (p. 31) quotes the first part of Lemma 3.7 as ≤ (M L_V L_g)^{s−1}; as printed false when M L_V L_g < 1: s = 2, one mode x, h = 0, P = ((x),(x)), v_P = L_V/2, L_V = 1 gives 1/2 > 1/4; (26) is unchanged
--   - correction: no condition on repeated indices inside a term → hypothesis ∀ p, DistinctIdx (P p): the entries of each P⁺ are pairwise distinct and so are those of each P⁻; reason: the proof (p. 22) counts Σ_k Σ_{P: P⁻(k)=x} |v_P| as Σ_{P ∋ x} |v_P|, which needs distinct entries; counterexample with repeats: one mode x, h = 0, P = P* = ((x,x),(x,x)), v_P = L_V/2: left side 2L_V > M L_V L_g = L_V; excluded terms have Ψ_P = 0
--   - generalization: Ω = Λ × {↑,↓} for a finite lattice Λ ⊂ ℤ^d, N = |Ω| → any finite mode type Ω, N = Fintype.card Ω; reason: the statement uses no lattice structure; Ω = Λ × {↑,↓} is the special case
--   - encoding: fermionic Fock space with CAR operators ψ_a, ψ_a† on Ω → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2, the mode a placed at position Fintype.equivFin Ω a; reason: every ordering of the modes gives a unitarily equivalent CAR representation; traces, Gibbs expectations and Green's functions are unchanged
--   - generalization: M = max_P m_P (Definition 1), the maximal interaction size → M is any upper bound: hypotheses ∀ p, 1 ≤ m_{P_p} and m_{P_p} ≤ M; reason: the bound is stated for every upper bound of the sizes, in particular for the maximum; the standing 1 ≤ m_P is kept
--   - encoding: the list 𝒫 of multi-indices P with coefficients v_P → a finite index type ι with terms P : ι → Term Ω (repeats allowed) and coefficients v : ι → ℂ; P_1..P_s ∈ 𝒫 is p : Fin s → ι; reason: same lists and sums
--   - encoding: labelled tree T ∈ 𝒯([s]) with edges (i,j), i < j → T : SimpleGraph (Fin s) with T.IsTree; the product over TEdge T; reason: same trees and edges
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Lemma 3.7, p. 22

import Definitions.hex_41.hex_53.Def_CumulantFermion_Tree

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

open Classical in
/-- **Lemma 3.7**, with the exponent `s − 1` in (25) and distinct indices within each term. Under the
hypotheses of Lemma 3.6, for every `s ≥ 1`, tree `T` on `[s]` and `τ ∈ [0, β]^s`:
(25) for fixed `P_1 ∈ 𝒫`, `Σ_{P_2..P_s} |v_{P_2}⋯v_{P_s}| Π_{(i,j)∈T} M_{τ_i,τ_j}(P_i, P_j) ≤ (M L_V L_g)^{s−1}`;
(26) `Σ_{P_1..P_s} |v_{P_1}⋯v_{P_s}| Π_{(i,j)∈T} M_{τ_i,τ_j}(P_i, P_j) ≤ N (M L_V L_g)^s`, `N = |Ω|`
(arXiv:2512.12010v2, Lemma 3.7, p. 22). -/
theorem lemma_3_7 {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β) {ι : Type} [Fintype ι] (P : ι → Term Ω) (v : ι → ℂ) (M : ℕ)
    (hm : ∀ p, 1 ≤ (P p).m) (hM : ∀ p, (P p).m ≤ M) (hdist : ∀ p, (P p).DistinctIdx)
    (Lg LV : ℝ) (hg : IsLgSummable β h Lg) (hV : IsLVSummable P v LV) (s : ℕ) (hs : 1 ≤ s)
    (T : SimpleGraph (Fin s)) (hT : T.IsTree) (τ : Fin s → ℝ) (hτ : ∀ i, τ i ∈ Set.Icc 0 β) :
    (∀ p₁ : ι,
      ∑ p ∈ Finset.univ.filter (fun p : Fin s → ι => p ⟨0, hs⟩ = p₁),
          (∏ i ∈ Finset.univ.filter (fun i : Fin s => i.val ≠ 0), ‖v (p i)‖) *
            ∏ e : TEdge T, Mamp β h (τ e.1.1) (τ e.1.2) (P (p e.1.1)) (P (p e.1.2))
        ≤ ((M : ℝ) * LV * Lg) ^ (s - 1)) ∧
    ∑ p : Fin s → ι, (∏ i, ‖v (p i)‖) *
          ∏ e : TEdge T, Mamp β h (τ e.1.1) (τ e.1.2) (P (p e.1.1)) (P (p e.1.2))
      ≤ (Fintype.card Ω : ℝ) * ((M : ℝ) * LV * Lg) ^ s := by sorry

end CumulantFermion
