-- Prove2me | Theorems.hex_d9.hex_ba.Thm_OneBitRenyi_lemma_4_4
-- name    : OneBitRenyi.lemma_4_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:49.176945+00:00
-- url     : https://prove2.me/theorems/d9ba65ce-ceb1-585f-a712-4f0628fb7a49
-- title:
--   Lemma 4.4 — the fibres of $\mu(s,t)=s^{-1}t$ on $S\times S$ for $G_{r,d}$ and $|S^{-1}S|=M_{r,K}$
-- statement:
--   For $G_{r,d}$, $r,d\ge2$, $k=|S_j|=2d=K/r$, the fibres of $\mu(s,t)=s^{-1}t$ on $S\times S$ are exactly of three types.
--
--   * The identity fibre $\mu^{-1}(e)=\{(s,s):s\in S\}$, of size $K$.
--   * Same-factor fibres: for $s\ne t$ in one $S_j$, the fibre of $s^{-1}t$ is $\{(s,t)\}$. There are $rk(k-1)=K^2/r-K$ of them.
--   * Mixed fibres: for $s\in S_j$, $t\in S_\ell$, $j\ne\ell$, $\mu^{-1}(s^{-1}t)=\{(s,t),(t^{-1},s^{-1})\}$ (41), of size two. There are $r(r-1)k^2/2=\frac{r-1}{2r}K^2$ of them.
--
--   These classes are disjoint and exhaust all fibres, and $|S^{-1}S|=1+(K^2/r-K)+\frac{r-1}{2r}K^2=\frac{r+1}{2r}K^2-K+1=M_{r,K}$ (42).
--
--   Differences from the source:
--   - encoding: the number of fibres of each type → the cardinality of the image under $\mu$ of the same-factor (resp. cross-factor) pairs, as a real number; reason: a fibre is determined by its group element; Lean convention
-- source:
--   G. Zhen, C. Zhu, R. Chen, X. Wang, Almost One Bit Violation of Minimum-Output Rényi Entropy Additivity Simultaneously at All Orders, arXiv:2609.18747v1, Lemma 4.4, p. 13

import Mathlib
import Definitions.hex_26.hex_d3.Def_OneBitRenyi_Model
import Definitions.hex_48.hex_ec.Def_OneBitRenyi_Quotient

open Matrix

namespace OneBitRenyi

/-- **Lemma 4.4** (relative-operation fibres), arXiv:2609.18747v1, pp. 13–14. For `G_{r,d}`,
`k = |S_j| = 2d = K/r`, the fibres of `μ(s,t) = s⁻¹t` on `S × S` are exactly:
the identity fibre `μ⁻¹(e) = {(s,s) : s ∈ S}` of size `K`; the same-factor fibres: for `s ≠ t` in one
`S_j` the fibre of `s⁻¹t` is `{(s,t)}`, and there are `rk(k−1) = K²/r − K` of them; the mixed
fibres: for `s ∈ S_j`, `t ∈ S_ℓ`, `j ≠ ℓ`, `μ⁻¹(s⁻¹t) = {(s,t), (t⁻¹,s⁻¹)}` (41), of size two, and
there are `r(r−1)k²/2 = ((r−1)/(2r))K²` of them. The three classes are disjoint and exhaust all
fibres, and `|S⁻¹S| = 1 + (K²/r − K) + ((r−1)/(2r))K² = ((r+1)/(2r))K² − K + 1 = M_{r,K}` (42). -/
theorem lemma_4_4 (r d : ℕ) (hr : 2 ≤ r) (hd : 2 ≤ d) :
    let K : ℝ := 2 * r * d
    let k : ℝ := 2 * d
    let same : Finset (G r d × G r d) :=
      Finset.univ.biUnion fun j => (Sfac r d j ×ˢ Sfac r d j).filter fun p => p.1 ≠ p.2
    let mixed : Finset (G r d × G r d) :=
      (Finset.univ.filter fun jl : Fin r × Fin r => jl.1 ≠ jl.2).biUnion
        fun jl => Sfac r d jl.1 ×ˢ Sfac r d jl.2
    -- identity fibre
    fibre (S r d) 1 = (S r d).image (fun s => (s, s)) ∧
    ((fibre (S r d) 1).card : ℝ) = K ∧
    -- same-factor fibres
    (∀ j, ∀ s ∈ Sfac r d j, ∀ t ∈ Sfac r d j, s ≠ t → fibre (S r d) (mu (s, t)) = {(s, t)}) ∧
    ((same.image mu).card : ℝ) = r * k * (k - 1) ∧ r * k * (k - 1) = K ^ 2 / r - K ∧
    -- mixed fibres
    (∀ j l, j ≠ l → ∀ s ∈ Sfac r d j, ∀ t ∈ Sfac r d l,
      fibre (S r d) (mu (s, t)) = {(s, t), (t⁻¹, s⁻¹)} ∧ (s, t) ≠ (t⁻¹, s⁻¹)) ∧
    ((mixed.image mu).card : ℝ) = r * (r - 1) * k ^ 2 / 2 ∧
    r * (r - 1) * k ^ 2 / 2 = (r - 1) / (2 * r) * K ^ 2 ∧
    -- the three classes are disjoint and exhaust all fibres
    Tset (S r d) = {1} ∪ same.image mu ∪ mixed.image mu ∧
    Disjoint ({1} : Finset (G r d)) (same.image mu) ∧
    Disjoint ({1} : Finset (G r d)) (mixed.image mu) ∧
    Disjoint (same.image mu) (mixed.image mu) ∧
    -- (42)
    ((Tset (S r d)).card : ℝ) = 1 + (K ^ 2 / r - K) + (r - 1) / (2 * r) * K ^ 2 ∧
    ((Tset (S r d)).card : ℝ) = Mrk r K := by sorry

end OneBitRenyi
