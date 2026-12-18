-- Prove2me | Theorems.hex_ac.hex_17.Thm_CumulantFermion_lemma_3_8
-- name    : CumulantFermion.lemma_3_8
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T10:46:41.176118+00:00
-- url     : https://prove2.me/theorems/ac17823c-7790-5d86-ad73-2766b4062147
-- title:
--   Lemma 3.8 (corrected: right side $C_dML_VK(1+\xi)(R+1+\xi)^{d-1}e^{-R/\xi}$; distinct indices) — far-term edge sum
-- statement:
--   For every $d$ there is $C_d>0$ such that for every finite $\Lambda\subset\mathbb Z^d$ (modes $\Lambda\times\{\uparrow,\downarrow\}$, $\ell^1$ distance), Hermitian $h$, $\beta\ge0$, terms with $1\le m_P\le M$ and pairwise distinct indices within $P^+$ and within $P^-$, $L_V$-summable $V$ and $(K,\xi)$-exponentially decaying $g$ ($\xi>0$), every $P^*\in\mathcal P$, $\tau,\tau^*\in[0,\beta]$ and $R\ge0$: $\sum_{P\in\mathcal P,\ \mathrm{dist}(P,P^*)>R}|v_P|\,M_{\tau,\tau^*}(P,P^*)\le C_dML_VK(1+\xi)(R+1+\xi)^{d-1}e^{-R/\xi}$.
--
--   Differences from the source:
--   - correction: right side C_d M L_V K ξ R^{d−1} e^{−R/ξ} → right side C_d M L_V K (1+ξ)(R+1+ξ)^{d−1} e^{−R/ξ}, for every R ≥ 0; reason: printed bound false (i) at R = 0, d ≥ 2 (right side 0, left side positive for any far term) and for R ≪ ξ, and (ii) for small ξ: d = 1, two sites at distance 1, K = max |g|e^{dist/ξ}, R = 1 − ξ² makes left/right ~ 1/(2C_1 ξ) → ∞ as ξ → 0, since the lattice sum Σ_{r>R} r^{d−1}e^{−r/ξ} gains the factor ξ only when ξ ≳ 1. The proof's estimate Σ_{r>R} C′_d r^{d−1}K e^{−r/ξ} ≤ C_d K (1+ξ)(R+1+ξ)^{d−1}e^{−R/ξ} holds for all R ≥ 0, ξ > 0; for ξ ≥ 1 and R ≥ dξ it is the printed bound up to the constant
--   - correction: no condition on repeated indices inside a term → hypothesis ∀ p, DistinctIdx (P p): the entries of each P⁺ are pairwise distinct and so are those of each P⁻; reason: the proof (p. 22) counts Σ_k Σ_{P: P⁻(k)=x} |v_P| as Σ_{P ∋ x} |v_P|, which needs distinct entries; counterexample with repeats: one mode x, h = 0, P = P* = ((x,x),(x,x)), v_P = L_V/2: left side 2L_V > M L_V L_g = L_V; excluded terms have Ψ_P = 0
--   - reading: dist = graph distance on the lattice Λ (Definition 3) → modeDist = ℓ¹ distance Σ_k |x_a(k) − x_b(k)| of the sites in ℤ^d, lifted to terms by the minimum over their sites; reason: the proofs count ℓ¹ spheres of ℤ^d (C'_d r^{d−1}); for an arbitrary Λ the induced graph distance can have larger spheres
--   - reading: τ, τ* (range unstated) → τ, τ* ∈ [0, β]; reason: the imaginary times of the section; the decay hypothesis covers τ − τ* ∈ [−β, β]
--   - encoding: R (unstated range), ξ → R ≥ 0, ξ > 0; reason: R is a radius and e^{−dist/ξ} needs ξ > 0
--   - encoding: fermionic Fock space with CAR operators ψ_a, ψ_a† on Ω → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2, the mode a placed at position Fintype.equivFin Ω a; reason: every ordering of the modes gives a unitarily equivalent CAR representation; traces, Gibbs expectations and Green's functions are unchanged
--   - generalization: M = max_P m_P (Definition 1), the maximal interaction size → M is any upper bound: hypotheses ∀ p, 1 ≤ m_{P_p} and m_{P_p} ≤ M; reason: the bound is stated for every upper bound of the sizes, in particular for the maximum; the standing 1 ≤ m_P is kept
--   - encoding: the list 𝒫 of multi-indices P with coefficients v_P → a finite index type ι with terms P : ι → Term Ω (repeats allowed) and coefficients v : ι → ℂ; P_1..P_s ∈ 𝒫 is p : Fin s → ι; reason: same lists and sums
--   - encoding: d the lattice dimension, C_d depending only on d → ∀ d : ℕ, ∃ C_d > 0 before all other data (d = 0 is the one-site lattice); reason: C_d is uniform in everything but d, as stated
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Lemma 3.8, p. 27

import Definitions.hex_78.hex_d0.Def_CumulantFermion_Series

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

open Classical in
/-- **Lemma 3.8**, corrected bound. For every dimension `d` there is `C_d > 0` such that: for every finite
`Λ ⊂ ℤ^d` (modes `Λ × {↑,↓}`, ℓ¹ lattice distance), Hermitian `h`, `β ≥ 0`, terms with `1 ≤ m_P ≤ M` and
distinct indices within each term, `V` `L_V`-summable and `g` `(K, ξ)`-exponentially decaying (`ξ > 0`), every
`P* ∈ 𝒫`, `τ, τ* ∈ [0, β]` and `R ≥ 0`:
`Σ_{P ∈ 𝒫, dist(P,P*) > R} |v_P| M_{τ,τ*}(P, P*) ≤ C_d M L_V K (1 + ξ)(R + 1 + ξ)^{d−1} e^{−R/ξ}`.
The printed right side `C_d M L_V K ξ R^{d−1} e^{−R/ξ}` fails for small `R` (`R = 0`, `d ≥ 2`) and for small `ξ`;
the corrected one equals it up to the constant when `ξ ≥ 1` and `R ≥ dξ`
(arXiv:2512.12010v2, Lemma 3.8, p. 27). -/
theorem lemma_3_8 (d : ℕ) :
    ∃ Cd : ℝ, 0 < Cd ∧
      ∀ (Λ : Finset (Fin d → ℤ)) (h : Matrix (LatMode Λ) (LatMode Λ) ℂ), h.IsHermitian →
      ∀ (β : ℝ), 0 ≤ β →
      ∀ {ι : Type} [Fintype ι] (P : ι → Term (LatMode Λ)) (v : ι → ℂ) (M : ℕ),
        (∀ p, 1 ≤ (P p).m) → (∀ p, (P p).m ≤ M) → (∀ p, (P p).DistinctIdx) →
      ∀ (LV K ξ : ℝ), 0 < ξ → IsLVSummable P v LV → IsDecaying β h modeDist K ξ →
      ∀ (ps : ι) (τ τs : ℝ), τ ∈ Set.Icc 0 β → τs ∈ Set.Icc 0 β → ∀ R : ℝ, 0 ≤ R →
        ∑ p ∈ Finset.univ.filter (fun p => ¬ WithinR modeDist R (P p) (P ps)),
            ‖v p‖ * Mamp β h τ τs (P p) (P ps)
          ≤ Cd * M * LV * K * (1 + ξ) * (R + 1 + ξ) ^ (d - 1) * Real.exp (-R / ξ) := by sorry

end CumulantFermion
