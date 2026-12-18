-- Prove2me | Theorems.hex_91.hex_01.Thm_ParSparseBlossom_lemma_S16
-- name    : ParSparseBlossom.lemma_S16
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T09:22:00.380209+00:00
-- url     : https://prove2.me/theorems/9101e981-c177-5c56-85a7-757f9d12abe5
-- title:
--   Lemma S16 — error-clustering threshold $p_k=O((p/p_{th})^{2^{k-1}})$ with $p_{th}$ of (S110) (corrected: locality for real $r\ge0$)
-- statement:
--   Let $G$ be a finite graph with positive weights and $w_{\max}$ its largest weight. Suppose $b^E_k\le\beta\lambda^{f(k+1)}+w_{\max}$ and $d^E_k\le\gamma\lambda^{f(k)}-w_{\max}$ for $k\ge1$ (S107), where $\lambda>1$, $\beta,\gamma>0$, and $f$ is nonnegative and monotonically increasing on the positive integers with $\sum_{j=0}^{k-2}f(k-j)2^j\le c\,2^{k-1}$ for all $k\ge1$ (S108). Assume the hypotheses of Lemma S15 (locality with constants $A>0$, $\Lambda\ge0$, $\Delta\ge0$ for every real $r\ge0$; (S47); $d^E_{k+1}\ge4b^E_k+3d^E_k$) with $\mathbb P[N\supseteq S]\le\tilde p^{|S|}$ and $\tilde p\le\xi p$, $\xi\ge1$, $p\ge0$ (S3). Then, with
--   $$p_{th}=\frac1{\xi A\lambda^{c\Delta}\big(\lambda^{-f(1)}+\Lambda(\beta+\frac{\gamma+w_{\max}\lambda^{-f(1)}}2)\big)^\Delta}$$
--   and the constant $C=\big[A(\lambda^{-f(1)}+\Lambda(\beta+\frac{\gamma+w_{\max}\lambda^{-f(1)}}2))^\Delta\big]^{-1}$ of (S118)-(S119), independent of $k$, every edge $e$ and every $k\ge1$ satisfy $\mathbb P[e\in N_k]\le C\,(p/p_{th})^{2^{k-1}}$. In particular $p_k=O((p/p_{th})^{2^{k-1}})$.
--
--   Differences from the source:
--   - correction: assumptions of Lemma S15 as printed (locality for integer r ≥ 0) → locality for every real r ≥ 0; reason: inherited from Lemma S15, whose printed form is false for non-integer edge distances (DISPROOF.md); with the even integer weights of p. 4 the two forms coincide; excluded cases: graphs that satisfy the bound only at integer radii
--   - reading: p_k = O((p/p_th)^{2^{k-1}}) → an explicit constant C, the O(1) of (S119), valid for every k ≥ 1; reason: the O(·) is over k; stating the proof's constant is the brief's reading and is a stronger form of the existential
--   - reading: constants A, Λ, Δ of the locality condition; "β, γ > 0 scale linearly with w_max"; f : ℤ_{>0} → ℝ_{≥0} → A > 0, Λ ≥ 0, Δ ≥ 0; β, γ > 0 arbitrary; f : ℕ → ℝ, nonnegative and increasing on k ≥ 1 (value at 0 unused); reason: the source's constants are positive (A = 12√3π, Λ = 2/w_min, Δ = 3); the linear scaling with w_max is a remark about the later choice (S217), not a hypothesis
--   - encoding: a random faulty-edge set N with Pr[N ⊇ S] ≤ p̃^{|S|} for every S ⊆ E (S2) → a probability mass function μ on edge sets with μ{N : S ⊆ N} ≤ p̃^{|S|} (HasEdgeRate); reason: Lean convention; the same random objects
--   - encoding: d_V, d_E, set distances and diameters as minima and maxima (the distance to the empty set is +∞, Sec. S2) → extended distances in [0, ∞] (∞ between components); diam(C) ≤ d as "every pair within d", dist(C, C') > b as "every pair farther than b"; reason: Lean convention; the same values and the same truth on every graph where the source's quantities are defined
-- source:
--   Mikami, Yamasaki, Sparse-Blossom Decoding in o(1) Time, arXiv:2609.12262v1, Lemma S16, p. 26

import Mathlib
import Definitions.hex_03.hex_ed.Def_ParSparseBlossom_Clustering
import Definitions.hex_c7.hex_a1.Def_ParSparseBlossom_Parameters

set_option autoImplicit false

open scoped ENNReal NNReal
open Filter

namespace ParSparseBlossom

open WGraph

/-- Lemma S16 (arXiv:2609.12262v1, p. 26), threshold theorem on error clustering (with the
corrected locality hypothesis of Lemma S15): suppose `b^E_k ≤ βλ^{f(k+1)} + w_max` and
`d^E_k ≤ γλ^{f(k)} - w_max` (S107), with `λ > 1`, `β, γ > 0`, `f : ℤ_{>0} → ℝ_{≥0}` monotonically
increasing with `Σ_{j=0}^{k-2} f(k-j) 2^j ≤ c 2^{k-1}` (S108), and that the assumptions of Lemma S15
hold with `p̃ ≤ ξp` (S3). Then `p_k = O((p/p_th)^{2^{k-1}})` with
`p_th = 1/(ξAλ^{cΔ}(λ^{-f(1)} + Λ(β + (γ + w_max λ^{-f(1)})/2))^Δ)` (S110); explicitly, for every
`k ≥ 1` and every edge `e`, `P[e ∈ N_k] ≤ C (p/p_th)^{2^{k-1}}` with the constant
`C = [A(λ^{-f(1)} + Λ(β + (γ + w_max λ^{-f(1)})/2))^Δ]^{-1}` of (S118)-(S119), independent of `k`. -/
theorem lemma_S16 {V : Type*} [Fintype V] (W : WGraph V) (hpos : W.PosWeights)
    (ξ p pt : ℝ) (hξ : 1 ≤ ξ) (hp : 0 ≤ p) (hpt : pt ≤ ξ * p)
    (μ : PMF (Set W.G.edgeSet)) (hμ : W.HasEdgeRate μ pt)
    (A Λ Δ : ℝ) (hA : 0 < A) (hΛ : 0 ≤ Λ) (hΔ : 0 ≤ Δ) (hloc : W.LocalityReal A Λ Δ)
    (lam β γ c : ℝ) (hlam : 1 < lam) (hβ : 0 < β) (hγ : 0 < γ)
    (f : ℕ → ℝ) (hf0 : ∀ k, 1 ≤ k → 0 ≤ f k) (hfmono : ∀ m n, 1 ≤ m → m ≤ n → f m ≤ f n)
    (hfc : ∀ k, 1 ≤ k → ∑ j ∈ Finset.range (k - 1), f (k - j) * 2 ^ j ≤ c * 2 ^ (k - 1))
    (dE bE : ℕ → ℝ) (hb : ∀ k, 1 ≤ k → bE k ≤ β * lam ^ f (k + 1) + W.wmax)
    (hd : ∀ k, 1 ≤ k → dE k ≤ γ * lam ^ f k - W.wmax) (hsc : ScaleSeq dE bE)
    (hsep : ∀ k, 1 ≤ k → 4 * bE k + 3 * dE k ≤ dE (k + 1)) :
    ∀ k, 1 ≤ k → ∀ e : W.G.edgeSet,
      μ.toOuterMeasure {N | e ∈ W.eResid dE bE N k} ≤
        ENNReal.ofReal
          ((1 / (A * (lam ^ (-f 1) + Λ * (β + (γ + W.wmax * lam ^ (-f 1)) / 2)) ^ Δ)) *
            (p / pthS110 ξ A lam c Δ Λ β γ W.wmax (f 1)) ^ (2 ^ (k - 1))) := by sorry

end ParSparseBlossom
