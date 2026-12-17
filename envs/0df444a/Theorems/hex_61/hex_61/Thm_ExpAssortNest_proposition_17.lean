-- Prove2me | Theorems.hex_61.hex_61.Thm_ExpAssortNest_proposition_17
-- name    : ExpAssortNest.proposition_17
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:13:59.333912+00:00
-- url     : https://prove2.me/theorems/616146f0-83a5-5382-9bbd-0f5e11a9afc6
-- title:
--   Proposition 17 — d-level model: sibling items share boost factors; a partially offered parent separates
-- statement:
--   In the d-level Nested Logit model, assume Assumption 15 for pairs of item-level nests on a family $F$, and take $S\in F$. For all $i,j\in S$: I. if $j\in N_{\mathrm{par}}(i)$ then $\mathrm{BF}(i,S)=\mathrm{BF}(j,S)$; II. if $j\notin N_{\mathrm{par}}(i)$ and some $k\in N_{\mathrm{par}}(i)$ has $k\notin S$, then $\mathrm{BF}(i,S)\neq\mathrm{BF}(j,S)$.
--
--   Differences from the source:
--   - generalization: Assumption 15 over all pairs of distinct nests → Assumption 15 only for pairs of item-level nests (parents of items), GeneralPositionItemLevel; reason: implied by the printed assumption, which is violated identically whenever a fully offered nest has a partially offered parent; the proof (p. 44) applies it only to N_par(i), N_par(j)
--   - generalization: S ∈ S, the Section 3 design → S ∈ F for any finite family F on which the assumption holds; reason: the proof uses only Assumption 15 at S
--   - generalization: a rooted tree of depth d (every leaf at depth d) → any finite rooted tree with the items as leaves (DLevelNL n m); reason: the depth-d trees are instances; the proof does not use the depth
--   - reading: j ∈ N_par(i) → parItem j = parItem i (j is an item child of i's parent); reason: N_par(i) as a set of items, as in the proof (p. 43)
--   - encoding: items [n] = {1,…,n}, outside option 0, digit positions ℓ = 1..L, digits 0..b−1, adjacency entries in {0, 1, null} → Fin n, none : Option (Fin n), Fin L, Fin b, Option Bool (none = null); reason: Lean convention; same instances
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Proposition 17, pp. 43–44

import Mathlib
import Definitions.hex_07.hex_fc.Def_ExpAssortNest_DLevelModel
import Definitions.hex_49.hex_bd.Def_ExpAssortNest_DLevelGeneralPosition

namespace ExpAssortNest

/-- **Proposition 17** (Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest
Identification, arXiv:2602.16137v2, Proposition 17, p. 43). Suppose Assumption 15 holds and take
any experimental assortment `S ∈ S`. For all `i, j ∈ S`:
I. if `j ∈ N_par(i)` then `BF(i, S) = BF(j, S)`;
II. if `j ∉ N_par(i)` and `k ∈ N_par(i)`, `k ∉ S`, then `BF(i, S) ≠ BF(j, S)`.

**Formalization Note.**
* The model is any finite nesting tree `DLevelNL n m` (Appendix C, no outside option).
* `j ∈ N_par(i)` is `T.parItem j = T.parItem i` (`j` is an item child of `i`'s parent).
* Assumption 15 is assumed only for pairs of item-level nests (parents of items),
  `GeneralPositionItemLevel`, which the printed Assumption 15 implies.
* `S` ranges over an arbitrary finite family `F` on which that assumption holds (the paper's
  `F` is the Section 3 design). -/
theorem proposition_17 {n m : ℕ} (T : DLevelNL n m) (F : Finset (Finset (Fin n)))
    (h15 : T.GeneralPositionItemLevel F) (S : Finset (Fin n)) (hS : S ∈ F) :
    ∀ i ∈ S, ∀ j ∈ S,
      (T.parItem j = T.parItem i → T.bf i S = T.bf j S) ∧
      (∀ k : Fin n, T.parItem j ≠ T.parItem i → T.parItem k = T.parItem i → k ∉ S →
        T.bf i S ≠ T.bf j S) := by sorry

end ExpAssortNest
