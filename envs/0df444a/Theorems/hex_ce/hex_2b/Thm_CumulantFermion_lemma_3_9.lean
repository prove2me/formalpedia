-- Prove2me | Theorems.hex_ce.hex_2b.Thm_CumulantFermion_lemma_3_9
-- name    : CumulantFermion.lemma_3_9
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:42.829481+00:00
-- url     : https://prove2.me/theorems/ce2b1460-b33f-5501-9208-c9427d8d53ad
-- title:
--   Lemma 3.9 (corrected: $(1+\xi)$ and $(R+1+\xi)$ in (31) and $(1+\xi)^d$ in the condition) — truncation error (31) and $|\sum\hat\Xi_s-\sum\Xi_s|=\mathcal O(N\epsilon)$
-- statement:
--   There are an absolute constant $C>0$ and, for every $d$, a constant $C_d>0$ such that: (31) for every lattice model as in Lemma 3.8, every $s\ge1$, tree $T$ on $[s]$, $\tau\in[0,\beta]^s$ and $R\ge0$, $\sum_{(P_1..P_s)\in\mathcal P^s\setminus\mathcal P^s_R}|v_{P_1}\cdots v_{P_s}|\prod_{(i,j)\in T}M_{\tau_i,\tau_j}(P_i,P_j)\le s\,C_d^{s-1}L_V^sM^{s-1}NK^{s-1}(1+\xi)^{1+d(s-2)}(R+1+\xi)^{d-1}e^{-R/\xi}$; and for all $M,L_V,K,\xi>0$ there are $c_1,c_2>0$ depending only on them (and $d$) such that whenever $\beta4^MML_VK(1+\xi)^dC_d\le C$: $|\sum_{s=1}^S\hat\Xi_s-\sum_{s=1}^S\Xi_s|\le c_2N\epsilon$ for every such model (here repeated indices inside a term are allowed), every $\epsilon\in(0,1)$, every $R\ge c_1(1+\log(1/\epsilon))$ and every $S$.
--
--   Differences from the source:
--   - correction: (31) with ξ^{1+d(s−2)} R^{d−1}, and the condition β 4^M M L_V K ξ^d C_d ≤ C → (31) with (1+ξ)^{1+d(s−2)} (R+1+ξ)^{d−1}, and the condition β 4^M M L_V K (1+ξ)^d C_d ≤ C; reason: (31) is built from Lemma 3.8 (one far edge) and L_g ≤ C_d K ξ^d (other edges); both fail for small R or small ξ (Lemma 3.8 counterexamples; Σ_b K e^{−dist/ξ} ≥ K while C_d K ξ^d → 0 as ξ → 0); with Lemma 3.8 corrected the same proof gives the corrected forms, which agree with the printed ones up to constants when ξ ≥ 1 and R ≥ dξ
--   - correction: no condition on repeated indices inside a term → hypothesis ∀ p, DistinctIdx (P p) in (31) only: the entries of each P⁺ are pairwise distinct and so are those of each P⁻; the truncation-error clause allows repeated indices; reason: the proof (p. 22) counts Σ_k Σ_{P: P⁻(k)=x} |v_P| as Σ_{P ∋ x} |v_P|, which needs distinct entries; counterexample with repeats: one mode x, h = 0, P = P* = ((x,x),(x,x)), v_P = L_V/2: left side 2L_V > M L_V L_g = L_V; excluded terms have Ψ_P = 0
--   - reading: 𝒪(Nϵ) with R = 𝒪(log(1/ϵ)) (calligraphic: constants may depend on M, d and the model parameters) → ∃ c_1, c_2 > 0 depending only on (M, d, L_V, K, ξ) such that the error is ≤ c_2 N ϵ for all ϵ ∈ (0,1), R ≥ c_1(1 + log(1/ϵ)) and all S; reason: the Scaling considerations (p. 15) define 𝒪; C is absolute
--   - reading: Ξ_s, Ξ̂_s with the printed tree terms α_{T,χ} Π g h_τ → Ξ_s, Ξ̂_s with the corrected tree terms of Theorem 4.4; reason: the printed tree form is not the cumulant (Theorem 4.4 is false as printed); the bound only uses |h_τ| ≤ 2^{2Ms}, which holds for either
--   - reading: dist = graph distance on the lattice Λ (Definition 3) → modeDist = ℓ¹ distance Σ_k |x_a(k) − x_b(k)| of the sites in ℤ^d, lifted to terms by the minimum over their sites; reason: the proofs count ℓ¹ spheres of ℤ^d (C'_d r^{d−1}); for an arbitrary Λ the induced graph distance can have larger spheres
--   - encoding: fermionic Fock space with CAR operators ψ_a, ψ_a† on Ω → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2, the mode a placed at position Fintype.equivFin Ω a; reason: every ordering of the modes gives a unitarily equivalent CAR representation; traces, Gibbs expectations and Green's functions are unchanged
--   - generalization: M = max_P m_P (Definition 1), the maximal interaction size → M is any upper bound: hypotheses ∀ p, 1 ≤ m_{P_p} and m_{P_p} ≤ M; reason: the bound is stated for every upper bound of the sizes, in particular for the maximum; the standing 1 ≤ m_P is kept
--   - encoding: the list 𝒫 of multi-indices P with coefficients v_P → a finite index type ι with terms P : ι → Term Ω (repeats allowed) and coefficients v : ι → ℂ; P_1..P_s ∈ 𝒫 is p : Fin s → ι; reason: same lists and sums
--   - encoding: d the lattice dimension, C_d depending only on d → ∀ d : ℕ, ∃ C_d > 0 before all other data (d = 0 is the one-site lattice); reason: C_d is uniform in everything but d, as stated
--   - encoding: τ ∈ [0,β]^s, R (unstated range) → τ ∈ [0,β]^s, R ≥ 0, ξ > 0; reason: radius and decay length
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Lemma 3.9, p. 27

import Definitions.hex_78.hex_d0.Def_CumulantFermion_Series

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

open Classical in
/-- **Lemma 3.9** (error bound of the truncation), corrected bound. There is an absolute `C > 0` and, for
every dimension `d`, a constant `C_d > 0` such that (31) for every lattice model as in Lemma 3.8, every
`s ≥ 1`, tree `T` on `[s]`, `τ ∈ [0, β]^s` and `R ≥ 0`:
`Σ_{(P_1..P_s) ∈ 𝒫^s ∖ 𝒫^s_R} |v_{P_1}⋯v_{P_s}| Π_{(i,j)∈T} M_{τ_i,τ_j}(P_i, P_j)
   ≤ s C_d^{s−1} L_V^s M^{s−1} N K^{s−1} (1+ξ)^{1+d(s−2)} (R+1+ξ)^{d−1} e^{−R/ξ}`;
and, consequently, for all `M, L_V, K, ξ` there are `c_1, c_2 > 0` (depending only on them) such that
whenever `β 4^M M L_V K (1+ξ)^d C_d ≤ C` (for every such lattice model, repeated indices inside a term
allowed here), `|Σ_{s=1}^S Ξ̂_s − Σ_{s=1}^S Ξ_s| ≤ c_2 N ϵ` for every `ϵ ∈ (0,1)`,
every `R ≥ c_1 (1 + log(1/ϵ))` and every `S`. The printed `ξ` and `R^{d−1}` (also `ξ^d` in the
smallness condition) fail for small `R` or small `ξ`; `Ξ_s`, `Ξ̂_s` use the corrected tree terms of
Theorem 4.4 (arXiv:2512.12010v2, Lemma 3.9, p. 27). -/
theorem lemma_3_9 :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, ∃ Cd : ℝ, 0 < Cd ∧
      (∀ (Λ : Finset (Fin d → ℤ)) (h : Matrix (LatMode Λ) (LatMode Λ) ℂ), h.IsHermitian →
        ∀ (β : ℝ), 0 ≤ β →
        ∀ {ι : Type} [Fintype ι] (P : ι → Term (LatMode Λ)) (v : ι → ℂ) (M : ℕ),
          (∀ p, 1 ≤ (P p).m) → (∀ p, (P p).m ≤ M) → (∀ p, (P p).DistinctIdx) →
        ∀ (LV K ξ : ℝ), 0 < ξ → IsLVSummable P v LV → IsDecaying β h modeDist K ξ →
        ∀ (s : ℕ), 1 ≤ s → ∀ (T : SimpleGraph (Fin s)), T.IsTree →
        ∀ τ : Fin s → ℝ, (∀ i, τ i ∈ Set.Icc 0 β) → ∀ R : ℝ, 0 ≤ R →
          ∑ p ∈ Finset.univ.filter (fun p : Fin s → ι => ¬ IsRGood modeDist R T (P ∘ p)),
              (∏ i, ‖v (p i)‖) *
                ∏ e : TEdge T, Mamp β h (τ e.1.1) (τ e.1.2) (P (p e.1.1)) (P (p e.1.2))
            ≤ s * Cd ^ (s - 1) * LV ^ s * (M : ℝ) ^ (s - 1) * (Fintype.card (LatMode Λ) : ℝ) *
                K ^ (s - 1) * (1 + ξ) ^ (1 + (d : ℤ) * ((s : ℤ) - 2)) * (R + 1 + ξ) ^ (d - 1) *
                Real.exp (-R / ξ)) ∧
      (∀ (M : ℕ) (LV K ξ : ℝ), 0 < ξ →
        ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ (β : ℝ), 0 ≤ β → β * 4 ^ M * M * LV * K * (1 + ξ) ^ d * Cd ≤ C →
        ∀ (Λ : Finset (Fin d → ℤ)) (h : Matrix (LatMode Λ) (LatMode Λ) ℂ), h.IsHermitian →
        ∀ {ι : Type} [Fintype ι] (P : ι → Term (LatMode Λ)) (v : ι → ℂ),
          (∀ p, 1 ≤ (P p).m) → (∀ p, (P p).m ≤ M) →
          IsLVSummable P v LV → IsDecaying β h modeDist K ξ →
        ∀ ϵ : ℝ, 0 < ϵ → ϵ < 1 → ∀ R : ℝ, c₁ * (1 + Real.log (1 / ϵ)) ≤ R → ∀ S : ℕ,
          ‖∑ s ∈ Finset.Icc 1 S, XiHatS β h P v modeDist R s - ∑ s ∈ Finset.Icc 1 S, XiS β h P v s‖
            ≤ c₂ * (Fintype.card (LatMode Λ) : ℝ) * ϵ) := by sorry

end CumulantFermion
