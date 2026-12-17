-- Prove2me | Theorems.hex_67.hex_a0.Thm_RandRegSparse_lemma_4_6
-- name    : RandRegSparse.lemma_4_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:44:01.460363+00:00
-- url     : https://prove2.me/theorems/67a058b5-f33e-59c6-b922-5040c0c88e96
-- title:
--   Lemma 4.6 — structural properties of $G(n,d)$: no large independent set, no big cut, little congestion, no small component (corrected: (4.6) and (4.7) for $d<n$)
-- statement:
--   Fix $p\in(0,1)$, $q=1-p$. For every $\delta>0$ there are $\eta>0$, $\gamma>0$ and $N$ with the following property. Take $n\ge N$, an integer $d\ge(1+\delta)\log n/\log(1/q)$ with $nd$ even, and a set $V$ of stations with $|V|\ge(1-\eta)np$; these are the conditions of Proposition 4.4. Let $\zeta=n^{-1-\delta/4}$. Then for $G\sim G(n,d)$:
--
--   - (4.6) if moreover $d<n$: $P_G\{\mathrm{Ind}(G)\ge2n\log d/d\}\le\zeta$;
--   - (4.7) if moreover $d<n$: $P_G\{\exists$ disjoint $U,W\subset[n]$ with $|U|,|W|\ge4n\log d/d$ and $e(U,W)=0\}\le\zeta$;
--   - (4.8) $P_G\{\exists$ disjoint $S,T\subset V$ with $|S|+1\le|T|\le\gamma n$ and $e(S,T)=e(V\setminus T,T)\ge|S|+1\}\le\zeta$;
--   - (4.9) $P_G\{X_1\ge1\}\le n^{-\delta/8}$ and $P_G\{\sum_{k=2}^{\lfloor\gamma n\rfloor}X_k\ge1\}\le\zeta$,
--
--   where $X_k$ is the number of connected components of $G[V]$ with $k$ vertices and $e(\cdot,\cdot)$ counts edges with multiplicity.
--
--   Differences from the source:
--   - correction: (4.6) and (4.7) for every d ≥ (1+δ) log n/log(1/q) → (4.6) and (4.7) for d < n; reason: as printed both are false for large d (DISPROOF.md): for (4.6), when 2n log d/d ≤ 1 (e.g. d = n³), Ind(G) ≥ 1 ≥ 2n log d/d for every outcome, so the probability is 1 > ζ; for (4.7), when 4n log d/d ≤ 1 (e.g. d ≈ 8n log n, even), two singletons qualify and a fixed pair is non-adjacent with probability ≥ (1 − 1/(n−2))^d ≈ n^{−8} > ζ once δ > 28; the proof (p. 44) treats d = Θ(log n), its Lemmas B.1 and B.2 give exp(−cn log d/d), which is ≤ ζ only for d of order at most n, and d < n is the range of degrees of a d-regular graph on n vertices; excluded: d ≥ n in (4.6) and (4.7) only; (4.8)–(4.9) keep every d
--   - reading: "under the same conditions as in Proposition 4.4"; ∃ γ → ∀ δ > 0, ∃ η > 0, ∃ γ > 0, ∃ N, ∀ n ≥ N, ∀ d, ∀ V; reason: the quantifier order of Proposition 4.4 as read there; γ depends on δ and η (p. 44)
--   - reading: upper summation limit γn → ⌊γn⌋; reason: footnote 1 (p. 9) rounds cardinalities; component sizes are integers, so the sums agree
--   - encoding: G ∼ G(n,d) for every n → n restricted to Even (n*d); reason: G(n,d) is defined only for nd even (Definition 4.2, p. 16); the published type is empty otherwise
--   - encoding: configuration-model multigraph G → its simple graph AFIsingKS.toGraph M; reason: self-loops and multi-edges do not affect matchings (p. 16)
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Lemma 4.6, p. 18

import Mathlib
import Definitions.hex_08.hex_6b.Def_RandRegSparse_Transport

namespace RandRegSparse

/-- **Lemma 4.6** (Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network
Designs, arXiv:2606.14995v2, Lemma 4.6, p. 18). Under the conditions of Proposition 4.4, let
`V = supp(D)`. There is `γ > 0` such that, with `ζ = n^{−1−δ/4}`,
(4.6) `P_G{Ind(G) ≥ 2n log d/d} ≤ ζ` (corrected: stated for `d < n`; see below),
(4.7) `P_G{∃ disjoint U, W ⊂ [n], |U|, |W| ≥ 4n log d/d : e(U, W) = 0} ≤ ζ` (corrected: stated for
`d < n`; see below),
(4.8) `P_G{∃ disjoint S, T ⊂ V, |S| + 1 ≤ |T| ≤ γn : e(S, T) = e(V \ T, T) ≥ |S| + 1} ≤ ζ`,
(4.9) `P_G{X₁ ≥ 1} ≤ n^{−δ/8}` and `P_G{∑_{k=2}^{γn} X_k ≥ 1} ≤ ζ`.

**Formalization Note.** The conditions of Proposition 4.4: `∀ δ > 0, ∃ η > 0`, sufficiently large
`n` (`∃ N, ∀ n ≥ N`), every integer `d ≥ (1 + δ) log n/log(1/q)` with `nd` even, every `V` with
`|V| ≥ (1 − η)np`; `γ` is chosen after `δ, η` (it depends on them, p. 44) and before `n`.
`Ind(G)` is `indepNum` of the simple graph `toGraph M` (self-loops ignored); `e(·,·)` counts
multiplicity in `M` (`cmEdgeCount`); `X_k` is `compCount (toGraph M) V k`; the upper summation
limit `γn` is `⌊γn⌋`.

**Correction (4.6), (4.7).** As printed, both are false for very large `d`. For (4.6): once
`2n log d/d ≤ 1` (for example `d = n³`), `Ind(G) ≥ 1 ≥ 2n log d/d` for every outcome, so the
probability is `1 > ζ`. For (4.7): once `4n log d/d ≤ 1` (for example `d` even with
`d ≈ 8n log n`), two singletons `U = {u}`, `W = {v}` qualify, and `u, v` are non-adjacent with
probability at least `(1 − 1/(n−2))^d ≈ n^{−8}`, which exceeds `ζ = n^{−1−δ/4}` for `δ > 28`. The
proof (p. 44) uses `d = Θ(log n)`: Lemmas B.1 and B.2 give `exp(−cn log d/d)`, which is at most `ζ`
only for `d` of order at most `n`. Clauses (4.6) and (4.7) are stated for `d < n`, the degrees of a
`d`-regular graph on `n` vertices; clauses (4.8) and (4.9) keep every `d` allowed by (4.2). -/
theorem lemma_4_6 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ γ : ℝ, 0 < γ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ d : ℕ,
      (1 + δ) * Real.log n / Real.log (1 / (1 - p)) ≤ (d : ℝ) → Even (n * d) →
      ∀ V : Finset (Fin n), (1 - η) * n * p ≤ (V.card : ℝ) →
        (d < n → AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
            2 * n * Real.log d / d ≤ ((AFIsingKS.toGraph M).indepNum : ℝ)) ≤
          (n : ℝ) ^ (-1 - δ / 4)) ∧
        (d < n → AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d => ∃ U W : Finset (Fin n),
            Disjoint U W ∧ 4 * n * Real.log d / d ≤ (U.card : ℝ) ∧
            4 * n * Real.log d / d ≤ (W.card : ℝ) ∧ cmEdgeCount M U W = 0) ≤
          (n : ℝ) ^ (-1 - δ / 4)) ∧
        AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d => ∃ S T : Finset (Fin n),
            S ⊆ V ∧ T ⊆ V ∧ Disjoint S T ∧ S.card + 1 ≤ T.card ∧ (T.card : ℝ) ≤ γ * n ∧
            cmEdgeCount M S T = cmEdgeCount M (V \ T) T ∧ S.card + 1 ≤ cmEdgeCount M S T) ≤
          (n : ℝ) ^ (-1 - δ / 4) ∧
        AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
            1 ≤ compCount (AFIsingKS.toGraph M) V 1) ≤ (n : ℝ) ^ (-δ / 8) ∧
        AFIsingKS.cmProb (fun M : AFIsingKS.Matching n d =>
            1 ≤ ∑ k ∈ Finset.Icc 2 ⌊γ * n⌋₊, compCount (AFIsingKS.toGraph M) V k) ≤
          (n : ℝ) ^ (-1 - δ / 4) := by sorry

end RandRegSparse
