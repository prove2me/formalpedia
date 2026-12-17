-- Prove2me | Theorems.hex_77.hex_48.Thm_MmsApsXos_lemma_2_1
-- name    : MmsApsXos.lemma_2_1
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T20:19:02.667486+00:00
-- url     : https://prove2.me/theorems/7748f7a3-f54a-5001-9729-cac3dc088c29
-- title:
--   Four-case structure lemma for bipartite graphs
-- statement:
--   Let $0<\varepsilon\le1/240$. For every bipartite graph $G(U,W,E)$ with $|U|=n$ and $|W|\ge n$ one of the following holds: (1) $G$ has a matching covering $U$; (2) $G$ has a maximal matching with at most $(1-\varepsilon)n$ edges; (3) there are partitions $(U_1,U_2)$ of $U$ and $(W_1,W_2)$ of $W$ with $|U_1|=|W_1|$, a perfect matching between $U_1$ and $W_1$ that is maximal in $G$, and $|N(u)|\le n-3|U_2|$ for all $u\in U_2$; (4) there are partitions $(U_1,U_2,U_3)$ and $(W_1,W_2,W_3)$ with a perfect matching between $U_1$ and $W_1$ ($|U_1|=|W_1|$), no edges between $U_2$ and $W_3$ or between $U_3$ and $W_2\cup W_3$, $(1-60\varepsilon)n\le|W_2|<|U_2|$, and for every $U_2'\subseteq U_2$ of size $|W_2|$ a perfect matching between $U_2'$ and $W_2$.
--
--   Differences from the source:
--   - encoding: bipartite graph G(U, W, E), partitions → finite types U, W, a relation E (decidable), partitions as disjoint covering finsets that may be empty; n − 3|U₂| compared in ℝ; reason: Lean convention; no instance changes
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Lemma 2.1, p. 14

import Mathlib
import Definitions.hex_65.hex_33.Def_MmsApsXos_Bipartite

namespace MmsApsXos

/-- **Lemma 2.1** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Lemma 2.1,
p. 14). Let `0 < ε ≤ 1/240`. For every bipartite graph `G(U, W, E)` with `|U| = n` and
`|W| ≥ n` one of the following holds:
1. `G` has a matching in which all of `U` is matched;
2. `G` has a maximal matching with at most `(1 − ε)n` edges;
3. there are partitions `(U₁, U₂)` of `U` and `(W₁, W₂)` of `W` with `|U₁| = |W₁|`, a perfect
   matching between `U₁` and `W₁` that is maximal in `G`, and `|N(u)| ≤ n − 3|U₂|` for every
   `u ∈ U₂`;
4. case 4 (`IsCase4`): partitions `(U₁, U₂, U₃)`, `(W₁, W₂, W₃)` with a perfect matching between
   `U₁` and `W₁`, no edges `U₂–W₃` and `U₃–(W₂ ∪ W₃)`, `(1 − 60ε)n ≤ |W₂| < |U₂|`, and a perfect
   matching between every `U₂' ⊆ U₂` of size `|W₂|` and `W₂`.

**Formalization Note.** `U`, `W` are finite types, `n = |U|`. Partitions allow empty parts. The
bound `n − 3|U₂|` is compared in `ℝ` (it may be negative). `N(u) = {w | E u w}`. -/
theorem lemma_2_1 {U W : Type} [Fintype U] [Fintype W] [DecidableEq U] [DecidableEq W]
    (E : U → W → Prop) [∀ u w, Decidable (E u w)] (ε : ℝ) (hε0 : 0 < ε) (hε : ε ≤ 1 / 240)
    (hW : Fintype.card U ≤ Fintype.card W) :
    (∃ Mt : Finset (U × W), IsMatching E Mt ∧ ∀ u : U, ∃ p ∈ Mt, p.1 = u) ∨
    (∃ Mt : Finset (U × W), IsMaximalMatching E Mt ∧
      (Mt.card : ℝ) ≤ (1 - ε) * (Fintype.card U : ℝ)) ∨
    (∃ (U₁ U₂ : Finset U) (W₁ W₂ : Finset W), IsPartition2 U₁ U₂ ∧ IsPartition2 W₁ W₂ ∧
      U₁.card = W₁.card ∧
      (∃ Mt : Finset (U × W), IsPerfectMatchingBetween E U₁ W₁ Mt ∧ IsMaximalMatching E Mt) ∧
      ∀ u ∈ U₂, ((Finset.univ.filter (fun w => E u w)).card : ℝ) ≤
        (Fintype.card U : ℝ) - 3 * (U₂.card : ℝ)) ∨
    (∃ (U₁ U₂ U₃ : Finset U) (W₁ W₂ W₃ : Finset W), IsCase4 E ε U₁ U₂ U₃ W₁ W₂ W₃) := by sorry

end MmsApsXos
