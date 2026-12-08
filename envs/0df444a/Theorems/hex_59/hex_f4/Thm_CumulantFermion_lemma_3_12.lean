-- Prove2me | Theorems.hex_59.hex_f4.Thm_CumulantFermion_lemma_3_12
-- name    : CumulantFermion.lemma_3_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T10:48:00.534093+00:00
-- url     : https://prove2.me/theorems/59f479eb-30c6-52d4-a07f-cb3a351d61db
-- title:
--   Lemma 3.12 (corrected: $(1+\xi)^d$ in the condition) — $|\sum_{s\le S}\hat\Xi^O_s-\sum_{s\le S}\Xi^O_s|\le\epsilon$ for $R=\mathcal O(\log(1/\epsilon))$
-- statement:
--   There are an absolute constant $C>0$ and, for every $d$, a constant $C_d>0$ such that for all $M,L_V,K,\xi>0$ there is $c_1>0$ depending only on them (and $d$) with: for every lattice model as in Lemma 3.8 (repeated indices inside a term allowed) with $\beta>0$ and $\beta4^MML_VK(1+\xi)^dC_d\le C$, every observable $O=\Psi_{P^*}$ with $m_{P^*}\le M$, every $\epsilon\in(0,1)$, $R\ge c_1(1+\log(1/\epsilon))$ and every $S$: $\big|\sum_{s=1}^S\hat\Xi^O_s-\sum_{s=1}^S\Xi^O_s\big|\le\epsilon$ (tree forms (35) and their restriction to $R$-good paths from $P^*$).
--
--   Differences from the source:
--   - correction: condition β 4^M M L_V K ξ^d C_d ≤ C → condition β 4^M M L_V K (1+ξ)^d C_d ≤ C; reason: the proof uses L_g ≤ C_d K ξ^d and Lemma 3.8, both false for small ξ (see Lemmas 3.8, 3.9); with (1+ξ) the proof goes through and agrees with the printed condition up to the constant when ξ ≥ 1
--   - encoding: error O(ϵ) (universal) with R = 𝒪(log(1/ϵ)) → error ≤ ϵ for R ≥ c_1(1 + log(1/ϵ)), c_1 depending only on (M, d, L_V, K, ξ); reason: a universal factor in front of ϵ is absorbed by enlarging the model-dependent c_1
--   - reading: Ξ^O_s, Ξ̂^O_s with the printed tree terms → tree forms with the corrected tree terms of Theorem 4.4; reason: as Lemma 3.9; the bound uses only |h_τ| ≤ 2^{2Ms}
--   - encoding: β (unstated), R → β > 0 (Ξ^O_s carries 1/β), ξ > 0; reason: nondegeneracy
--   - reading: dist = graph distance on the lattice Λ (Definition 3) → modeDist = ℓ¹ distance Σ_k |x_a(k) − x_b(k)| of the sites in ℤ^d, lifted to terms by the minimum over their sites; reason: the proofs count ℓ¹ spheres of ℤ^d (C'_d r^{d−1}); for an arbitrary Λ the induced graph distance can have larger spheres
--   - encoding: fermionic Fock space with CAR operators ψ_a, ψ_a† on Ω → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2, the mode a placed at position Fintype.equivFin Ω a; reason: every ordering of the modes gives a unitarily equivalent CAR representation; traces, Gibbs expectations and Green's functions are unchanged
--   - generalization: M = max_P m_P (Definition 1), the maximal interaction size → M is any upper bound: hypotheses ∀ p, 1 ≤ m_{P_p} and m_{P_p} ≤ M; reason: the bound is stated for every upper bound of the sizes, in particular for the maximum; the standing 1 ≤ m_P is kept
--   - encoding: the list 𝒫 of multi-indices P with coefficients v_P → a finite index type ι with terms P : ι → Term Ω (repeats allowed) and coefficients v : ι → ℂ; P_1..P_s ∈ 𝒫 is p : Fin s → ι; reason: same lists and sums
--   - encoding: d the lattice dimension, C_d depending only on d → ∀ d : ℕ, ∃ C_d > 0 before all other data (d = 0 is the one-site lattice); reason: C_d is uniform in everything but d, as stated
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Lemma 3.12, p. 32

import Definitions.hex_78.hex_d0.Def_CumulantFermion_Series

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

/-- **Lemma 3.12**, corrected smallness condition. There is an absolute `C > 0` and, for every `d`, a
constant `C_d > 0` such that for all `M, L_V, K, ξ` there is `c_1 > 0` (depending only on them) with: for
every lattice model as in Lemma 3.8 (repeated indices inside a term allowed) with `β > 0` and `β 4^M M L_V K (1+ξ)^d C_d ≤ C`, every observable
`O = Ψ_{P*}` with `m_{P*} ≤ M`, every `ϵ ∈ (0,1)`, `R ≥ c_1(1 + log(1/ϵ))` and `S`:
`|Σ_{s=1}^S Ξ̂^O_s − Σ_{s=1}^S Ξ^O_s| ≤ ϵ` (tree forms with the corrected tree terms of Theorem 4.4). The
printed `ξ^d` in the condition is `(1+ξ)^d` here (arXiv:2512.12010v2, Lemma 3.12, p. 32). -/
theorem lemma_3_12 :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, ∃ Cd : ℝ, 0 < Cd ∧
      ∀ (M : ℕ) (LV K ξ : ℝ), 0 < ξ →
      ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ (β : ℝ), 0 < β → β * 4 ^ M * M * LV * K * (1 + ξ) ^ d * Cd ≤ C →
      ∀ (Λ : Finset (Fin d → ℤ)) (h : Matrix (LatMode Λ) (LatMode Λ) ℂ), h.IsHermitian →
      ∀ {ι : Type} [Fintype ι] (P : ι → Term (LatMode Λ)) (v : ι → ℂ),
        (∀ p, 1 ≤ (P p).m) → (∀ p, (P p).m ≤ M) →
        IsLVSummable P v LV → IsDecaying β h modeDist K ξ →
      ∀ Ps : Term (LatMode Λ), Ps.m ≤ M →
      ∀ ϵ : ℝ, 0 < ϵ → ϵ < 1 → ∀ R : ℝ, c₁ * (1 + Real.log (1 / ϵ)) ≤ R → ∀ S : ℕ,
        ‖∑ n ∈ Finset.range S, XiOhat β h P v Ps modeDist R n -
            ∑ n ∈ Finset.range S, XiOtree β h P v Ps n‖ ≤ ϵ := by sorry

end CumulantFermion
