-- Prove2me | Theorems.hex_81.hex_a3.Thm_RandRegSparse_lemma_3_8
-- name    : RandRegSparse.lemma_3_8
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:37:16.503325+00:00
-- url     : https://prove2.me/theorems/81a390e2-8a8b-5fed-af7e-2fc2c8acc550
-- title:
--   Lemma 3.8 — demand monotonicity of the process-flexibility loss
-- statement:
--   Fix a bipartite graph $G$ with $n$ unit-capacity supply nodes, and $p\in(0,1)$.
--
--   (a) For every nonnegative demand vector $D$, every $j\in[n]$ and every $r\in[0,1/p]$: $L(G,D+re_j)\le L(G,D)+r$.
--
--   (b) If $0\le D'\le D$ componentwise and $\sum_jD_j\le n$, then $L(G,D')\le L(G,D)$.
--
--   Differences from the source:
--   - reading: D ∈ ℝⁿ in (a) → D ∈ ℝⁿ with D ≥ 0; reason: demand is a nonnegative vector (p. 4) and the LP (2.1) is infeasible, so L(G,D) is undefined, when some D_j < 0; excluded: vectors with a negative coordinate
--   - encoding: bipartite (multi)graph G → edge relation E : Fin n → Fin n → Prop; reason: multiplicities do not change (2.1)
-- source:
--   Li, Niu, Wei and Xu, Optimality of Random Regular Graphs in Sparse Network Designs, arXiv:2606.14995v2, Lemma 3.8, p. 14

import Mathlib
import Definitions.hex_70.hex_0b.Def_RandRegSparse_Flexibility

namespace RandRegSparse

/-- **Lemma 3.8** (Demand monotonicity; Li, Niu, Wei and Xu, Optimality of Random Regular Graphs
in Sparse Network Designs, arXiv:2606.14995v2, Lemma 3.8, p. 14). Fix a bipartite graph `G` with
`n` unit-capacity supply nodes.
(a) For every demand vector `D ≥ 0`, `j ∈ [n]` and `r ∈ [0, 1/p]`, `L(G, D + r e_j) ≤ L(G, D) + r`.
(b) If `0 ≤ D' ≤ D` componentwise and `∑_j D_j ≤ n`, then `L(G, D') ≤ L(G, D)`.

**Formalization Note.** `G` is its edge relation `E` (multiplicities do not affect (2.1)).
`p ∈ (0, 1)` is the section's standing parameter. The printed "`D ∈ ℝⁿ`" in (a) is read as
`D ∈ ℝⁿ_{≥0}`: demand is a nonnegative vector (p. 4), and (2.1) is infeasible, so `L(G, D)` is
undefined, when some `D_j < 0`. `r e_j` is `Pi.single j r`. -/
theorem lemma_3_8 (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) {n : ℕ} (E : Fin n → Fin n → Prop) :
    (∀ D : Fin n → ℝ, (∀ j, 0 ≤ D j) → ∀ (j : Fin n) (r : ℝ), r ∈ Set.Icc (0 : ℝ) (1 / p) →
        flexLoss E (D + Pi.single j r) ≤ flexLoss E D + r) ∧
    (∀ D D' : Fin n → ℝ, (∀ j, 0 ≤ D' j ∧ D' j ≤ D j) → ∑ j, D j ≤ (n : ℝ) →
        flexLoss E D' ≤ flexLoss E D) := by sorry

end RandRegSparse
