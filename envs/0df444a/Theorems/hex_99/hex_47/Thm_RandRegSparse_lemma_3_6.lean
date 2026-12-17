-- Prove2me | Theorems.hex_99.hex_47.Thm_RandRegSparse_lemma_3_6
-- name    : RandRegSparse.lemma_3_6
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:37:13.869937+00:00
-- url     : https://prove2.me/theorems/9947867e-ddac-5586-8c50-1e2f551e9a50
-- title:
--   Lemma 3.6 — three connectivity properties of $G(n,n,d)$ (corrected: $n\ge1$)
-- statement:
--   Fix $p\in(0,1)$, $q=1-p$. There are constants $\epsilon_0,c_1>0$ with the following property. Take $0<\epsilon<\epsilon_0$, $\delta\ge c_1\log\log(1/\epsilon)/\log(1/\epsilon)$ and an integer $d\ge(1+\delta)\log(1/\epsilon)/\log(1/q)$. Then there are constants $\gamma>0$ and $c\in(0,1)$ (independent of $n$ and $V$) such that the following holds for every $n\ge1$ and every set $V$ of demand nodes with $|V|=np$; these are the conditions of Proposition 3.5. Let $\zeta=n\exp(-\delta n\epsilon\log(1/\epsilon)/8)$. Then for $G\sim G(n,n,d)$:
--
--   - (3.6) $P_G\{\exists S\subset[n],\ |S|>\epsilon^cn:\ |N(S)\cap V|<p(|S|-\epsilon n)\}\le\zeta$;
--   - (3.7) $P_G\{\exists S\subset[n],\ |S|\ge\epsilon n:\ e(S,V)\le\gamma|S|\}\le\zeta$;
--   - (3.8) $P_G\{\exists S\subset[n],\ T\subset V,\ \epsilon n\le|S|\le\epsilon^cn,\ |T|=\lfloor p(|S|-\epsilon n)\rfloor:\ e(S,T)>\gamma|S|\}\le\zeta$.
--
--   Here $S$ is a set of supply nodes and $e(\cdot,\cdot)$ counts edges with multiplicity.
--
--   Differences from the source:
--   - correction: every n (with |V| = np) → n ≥ 1; reason: at n = 0, ζ = 0 but S = ∅ satisfies the event of (3.7) (|S| = 0 ≥ εn = 0 and e(∅,V) = 0 ≤ 0), which has probability 1 > 0; the model has n ≥ 1 supply and demand nodes (p. 4); excluded case: n = 0 only
--   - reading: |T| = p(|S| − εn) → |T| = ⌊p(|S| − εn)⌋; reason: footnote 1 (p. 9) rounds cardinalities; rounding down is what the proof of Proposition 3.5 (p. 13) needs, since |N(S) ∩ V| < x implies |N(S) ∩ V| ≤ ⌊x⌋
--   - reading: "under the same conditions as in Proposition 3.5 … there exist constants γ > 0 and c ∈ (0,1)" → γ and c chosen after ε, δ, d and before n, V; reason: the printed order puts them after the conditions, and "constants" means independent of n; they cannot be chosen before d, because for a fixed γ the event of (3.8) has probability → 1 as d → ∞ (e(S,T) ≈ d|S||T|/n > γ|S|) while ζ does not depend on d
--   - encoding: G ∼ G(n,n,d), a multigraph → uniform bijection σ of half-edges Fin n × Fin d; the loss is taken on its support σ.Adj; reason: the LP (2.1) depends only on which pairs are joined (p. 10); same law
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Lemma 3.6, p. 12

import Mathlib
import Definitions.hex_70.hex_0b.Def_RandRegSparse_Flexibility
import Definitions.hex_a7.hex_e4.Def_RandRegSparse_BipartiteConfig

namespace RandRegSparse

/-- **Lemma 3.6** (Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network
Designs, arXiv:2606.14995v2, Lemma 3.6, p. 12). Under the conditions of Proposition 3.5, let
`V = supp(D)` with `|V| = np`. There are constants `γ > 0` and `c ∈ (0, 1)` such that, with
`ζ = n exp(−δnε log(1/ε)/8)`,
(3.6) `P_G{∃ S ⊂ [n], |S| > ε^c n : |N(S) ∩ V| < p(|S| − εn)} ≤ ζ`,
(3.7) `P_G{∃ S ⊂ [n], |S| ≥ εn : e(S, V) ≤ γ|S|} ≤ ζ`,
(3.8) `P_G{∃ S ⊂ [n], T ⊂ V, εn ≤ |S| ≤ ε^c n, |T| = p(|S| − εn) : e(S, T) > γ|S|} ≤ ζ`.

**Formalization Note.** The conditions of Proposition 3.5 are quantified as there: `∃ ε₀, c₁ > 0`,
`∀ ε ∈ (0, ε₀)`, `∀ δ ≥ c₁ log log(1/ε)/log(1/ε)`, every integer `d ≥ (1 + δ) log(1/ε)/log(1/q)`,
every `n ≥ 1` and every `V` with `|V| = np`. As printed, "there exist constants `γ > 0` and
`c ∈ (0, 1)`" follows these conditions: `γ` and `c` are chosen after `ε, δ, d` and, being
constants, before `n` and `V`. (They may not be chosen before `d`: for a fixed `γ`, (3.8) fails once
`d` is large, since `e(S, T)` is then about `d|S||T|/n > γ|S|`.) `S` is a set of supply nodes and
`T ⊆ V` a set of demand nodes; `e(·,·)` counts multiplicity. The cardinality `p(|S| − εn)` in
(3.8) is rounded down (footnote 1, p. 9), the rounding used when the lemma is applied (p. 13).
`n ≥ 1` (see the item's differences). -/
theorem lemma_3_6 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c₁ : ℝ, 0 < c₁ ∧
      ∀ ε : ℝ, 0 < ε → ε < ε₀ →
      ∀ δ : ℝ, c₁ * Real.log (Real.log (1 / ε)) / Real.log (1 / ε) ≤ δ →
      ∀ d : ℕ, (1 + δ) * Real.log (1 / ε) / Real.log (1 / (1 - p)) ≤ (d : ℝ) →
      ∃ γ : ℝ, 0 < γ ∧ ∃ c : ℝ, 0 < c ∧ c < 1 ∧
      ∀ n : ℕ, 1 ≤ n → ∀ V : Finset (Fin n), (V.card : ℝ) = n * p →
        bcmProb (fun σ : BiConfig n d => ∃ S : Finset (Fin n), ε ^ c * n < (S.card : ℝ) ∧
            (((σ.nbhd S) ∩ V).card : ℝ) < p * ((S.card : ℝ) - ε * n)) ≤
          n * Real.exp (-(δ * n * ε * Real.log (1 / ε)) / 8) ∧
        bcmProb (fun σ : BiConfig n d => ∃ S : Finset (Fin n), ε * n ≤ (S.card : ℝ) ∧
            (σ.edgeCount S V : ℝ) ≤ γ * S.card) ≤
          n * Real.exp (-(δ * n * ε * Real.log (1 / ε)) / 8) ∧
        bcmProb (fun σ : BiConfig n d => ∃ S T : Finset (Fin n), T ⊆ V ∧
            ε * n ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ ε ^ c * n ∧
            T.card = ⌊p * ((S.card : ℝ) - ε * n)⌋₊ ∧ γ * S.card < (σ.edgeCount S T : ℝ)) ≤
          n * Real.exp (-(δ * n * ε * Real.log (1 / ε)) / 8) := by sorry

end RandRegSparse
