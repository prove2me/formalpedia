-- Prove2me | Theorems.hex_bf.hex_25.Thm_CumulantFermion_lemma_3_6
-- name    : CumulantFermion.lemma_3_6
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:43:05.785046+00:00
-- url     : https://prove2.me/theorems/bf254ba6-faeb-5694-9d17-92b17e6ad401
-- title:
--   Lemma 3.6 (corrected: distinct indices within each term) — $\sum_{P\in\mathcal P}|v_P|M_{\tau,\tau^*}(P,P^*)\le ML_VL_g$
-- statement:
--   For a finite mode set $\Omega$, Hermitian $h$, $\beta\ge0$, a finite family of terms with $1\le m_P\le M$ whose creation indices are pairwise distinct and whose annihilation indices are pairwise distinct, $L_g$-summable $g$ and $L_V$-summable $V$: for every $P^*\in\mathcal P$ and $\tau,\tau^*\in[0,\beta]$, $\sum_{P\in\mathcal P}|v_P|\,M_{\tau,\tau^*}(P,P^*)\le ML_VL_g$.
--
--   Differences from the source:
--   - correction: no condition on repeated indices inside a term → hypothesis ∀ p, DistinctIdx (P p): the entries of each P⁺ are pairwise distinct and so are those of each P⁻; reason: the proof (p. 22) counts Σ_k Σ_{P: P⁻(k)=x} |v_P| as Σ_{P ∋ x} |v_P|, which needs distinct entries; counterexample with repeats: one mode x, h = 0, P = P* = ((x,x),(x,x)), v_P = L_V/2: left side 2L_V > M L_V L_g = L_V; excluded terms have Ψ_P = 0
--   - generalization: Ω = Λ × {↑,↓} for a finite lattice Λ ⊂ ℤ^d, N = |Ω| → any finite mode type Ω, N = Fintype.card Ω; reason: the statement uses no lattice structure; Ω = Λ × {↑,↓} is the special case
--   - encoding: fermionic Fock space with CAR operators ψ_a, ψ_a† on Ω → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2, the mode a placed at position Fintype.equivFin Ω a; reason: every ordering of the modes gives a unitarily equivalent CAR representation; traces, Gibbs expectations and Green's functions are unchanged
--   - generalization: M = max_P m_P (Definition 1), the maximal interaction size → M is any upper bound: hypotheses ∀ p, 1 ≤ m_{P_p} and m_{P_p} ≤ M; reason: the bound is stated for every upper bound of the sizes, in particular for the maximum; the standing 1 ≤ m_P is kept
--   - encoding: the list 𝒫 of multi-indices P with coefficients v_P → a finite index type ι with terms P : ι → Term Ω (repeats allowed) and coefficients v : ι → ℂ; P_1..P_s ∈ 𝒫 is p : Fin s → ι; reason: same lists and sums
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Lemma 3.6, p. 21

import Definitions.hex_af.hex_3d.Def_CumulantFermion_Green

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- **Lemma 3.6**, with distinct indices within each term. If `g` is `L_g`-summable, `V` is `L_V`-summable,
every term has `1 ≤ m_P ≤ M` and pairwise distinct creation indices and pairwise distinct annihilation
indices, then for every `P* ∈ 𝒫` and `τ, τ* ∈ [0, β]`, `Σ_{P ∈ 𝒫} |v_P| M_{τ,τ*}(P, P*) ≤ M L_V L_g`
(arXiv:2512.12010v2, Lemma 3.6, p. 21). -/
theorem lemma_3_6 {Ω : Type} [Fintype Ω] [DecidableEq Ω] (h : Matrix Ω Ω ℂ) (hh : h.IsHermitian)
    (β : ℝ) (hβ : 0 ≤ β) {ι : Type} [Fintype ι] (P : ι → Term Ω) (v : ι → ℂ) (M : ℕ)
    (hm : ∀ p, 1 ≤ (P p).m) (hM : ∀ p, (P p).m ≤ M) (hdist : ∀ p, (P p).DistinctIdx)
    (Lg LV : ℝ) (hg : IsLgSummable β h Lg) (hV : IsLVSummable P v LV) (ps : ι) (τ τs : ℝ)
    (hτ : τ ∈ Set.Icc 0 β) (hτs : τs ∈ Set.Icc 0 β) :
    ∑ p, ‖v p‖ * Mamp β h τ τs (P p) (P ps) ≤ M * LV * Lg := by sorry

end CumulantFermion
