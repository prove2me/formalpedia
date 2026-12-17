-- Prove2me | Theorems.hex_d2.hex_a7.Thm_ExpAssortNest_proposition_18
-- name    : ExpAssortNest.proposition_18
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:14:23.65449+00:00
-- url     : https://prove2.me/theorems/d2a7848d-3341-5eb7-9beb-92db2da99403
-- title:
--   Proposition 18 — d-level model: items in different item-level nests are told apart
-- statement:
--   In the d-level Nested Logit model with the Section 3 design and Assumption 15 for pairs of item-level nests, let $i,j$ be items with $N_{\mathrm{par}}(i)\neq N_{\mathrm{par}}(j)$, not both $|N_{\mathrm{par}}(i)|=1$ and $|N_{\mathrm{par}}(j)|=1$. Then at least one holds: (a) some experimental assortment $S\ni i,j$ has $\mathrm{BF}(i,S)\neq\mathrm{BF}(j,S)$; (b) there are an item $k$ and distinct experimental assortments $S\ni j,k$ and $S'\ni i,k$ with $\mathrm{BF}(j,S)\neq\mathrm{BF}(k,S)$ and $\mathrm{BF}(i,S')=\mathrm{BF}(k,S')$. Statement (b) is as printed when $|N_{\mathrm{par}}(i)|\ge2$; when $|N_{\mathrm{par}}(i)|=1$ (so $|N_{\mathrm{par}}(j)|\ge2$), a case the printed Assumption 15 excludes, (b) is stated with $i$ and $j$ exchanged.
--
--   Differences from the source:
--   - generalization: the second bullet for (i, j), under the printed Assumption 15 → the second bullet for (i, j) when |N_par(i)| ≥ 2, and the second bullet with i and j exchanged when |N_par(i)| = 1; reason: under the printed Assumption 15 (with the tmp normalization of p. 45) |N_par(i)| = 1 cannot occur: a singleton item-level nest lies inside a proper design assortment whose parent is offered only partially, and the two Assumption 15 quantities then coincide for every parameter value; so on every source instance this is the printed conclusion. The exchanged bullet covers only the extra instances the item-level assumption admits, where the printed bullet can fail (n = 3, b = 2, σ(i) = 00, σ(j) = 11, σ(k′) = 01, N_par(i) = {i}, N_par(j) = {j, k′}); the proof's 'without loss of generality |N_par(i)| > 1' gives the exchanged bullet there
--   - reading: 'there exists an assortment S', 'two distinct experimental assortments S and S′' → experimental assortments of the design containing the compared items (i, j ∈ S in the first bullet; j, k ∈ S and i, k ∈ S′ in the second, or i, k ∈ S and j, k ∈ S′ when exchanged); reason: the proof's reading (p. 44); with arbitrary S and BF = 0 off S the first bullet is trivially true
--   - reading: no hypothesis printed in the proposition → the Section 3 design (IsEncoding σ) and Assumption 15 (item-level form) on it; reason: the standing context of Section C.1; the proof uses the design and Proposition 17
--   - generalization: Assumption 15 over all pairs of distinct nests → Assumption 15 only for pairs of item-level nests (parents of items), GeneralPositionItemLevel; reason: implied by the printed assumption, which is violated identically whenever a fully offered nest has a partially offered parent; the proof (p. 44) applies it only to N_par(i), N_par(j)
--   - generalization: a rooted tree of depth d (every leaf at depth d) → any finite rooted tree with the items as leaves (DLevelNL n m); reason: the depth-d trees are instances; the proof does not use the depth
--   - reading: |N_par(i)| → (sibItems i).card, the number of item children of i's parent; reason: N_par(i) as a set of items (p. 43); for an item whose parent also has internal-node children this is the tmp nest of p. 45
--   - encoding: items [n] = {1,…,n}, outside option 0, digit positions ℓ = 1..L, digits 0..b−1, adjacency entries in {0, 1, null} → Fin n, none : Option (Fin n), Fin L, Fin b, Option Bool (none = null); reason: Lean convention; same instances
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Proposition 18, p. 44

import Mathlib
import Definitions.hex_64.hex_b3.Def_ExpAssortNest_Design
import Definitions.hex_07.hex_fc.Def_ExpAssortNest_DLevelModel
import Definitions.hex_49.hex_bd.Def_ExpAssortNest_DLevelGeneralPosition

namespace ExpAssortNest

/-- **Proposition 18** (Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest
Identification, arXiv:2602.16137v2, Proposition 18, p. 44). Let `i, j` be items with
`N_par(i) ≠ N_par(j)`, not both `|N_par(i)| = 1` and `|N_par(j)| = 1`. Then at least one holds:
* there is an experimental assortment `S ∋ i, j` with `BF(i, S) ≠ BF(j, S)`;
* there are an item `k` and two distinct experimental assortments `S ∋ j, k`, `S' ∋ i, k` with
  `BF(j, S) ≠ BF(k, S)` and `BF(i, S') = BF(k, S')`.

**Formalization Note.**
* The design is `design σ` with `IsEncoding σ`; the model is any finite nesting tree.
* Assumption 15 (the standing hypothesis of Section C.1, used through Proposition 17) is
  assumed only for pairs of item-level nests, `GeneralPositionItemLevel (design σ)`, which the
  printed Assumption 15 implies.
* Assortments are experimental assortments containing the compared items, as in the proof.
* `|N_par(i)|` is `(T.sibItems i).card`.
* When `|N_par(i)| ≥ 2` the conclusion is the printed one. When `|N_par(i)| = 1` (so
  `|N_par(j)| ≥ 2`) the second bullet is stated with `i` and `j` exchanged. That case cannot
  occur under the printed Assumption 15 (with the `tmp` normalization of p. 45): a singleton
  item-level nest lies inside a proper design assortment whose parent is offered only
  partially, and Assumption 15's two quantities then coincide identically. Under the weaker
  item-level assumption it can occur, and the printed bullet for `(i, j)` can then fail
  (`n = 3`, `b = 2`, `σ(i) = 00`, `σ(j) = 11`, `σ(k') = 01`, `N_par(j) = {j, k'}`); the proof's
  "without loss of generality `|N_par(i)| > 1`" gives the exchanged bullet there. -/
theorem proposition_18 {n m L b : ℕ} (σ : Fin n → Fin L → Fin b) (hσ : IsEncoding σ)
    (T : DLevelNL n m) (h15 : T.GeneralPositionItemLevel (design σ)) (i j : Fin n)
    (hij : T.parItem i ≠ T.parItem j)
    (hns : ¬ ((T.sibItems i).card = 1 ∧ (T.sibItems j).card = 1)) :
    (∃ S ∈ design σ, i ∈ S ∧ j ∈ S ∧ T.bf i S ≠ T.bf j S) ∨
    (2 ≤ (T.sibItems i).card ∧
      ∃ k : Fin n, ∃ S ∈ design σ, ∃ S' ∈ design σ, S ≠ S' ∧
        j ∈ S ∧ k ∈ S ∧ i ∈ S' ∧ k ∈ S' ∧ T.bf j S ≠ T.bf k S ∧ T.bf i S' = T.bf k S') ∨
    ((T.sibItems i).card = 1 ∧
      ∃ k : Fin n, ∃ S ∈ design σ, ∃ S' ∈ design σ, S ≠ S' ∧
        i ∈ S ∧ k ∈ S ∧ j ∈ S' ∧ k ∈ S' ∧ T.bf i S ≠ T.bf k S ∧ T.bf j S' = T.bf k S') := by sorry

end ExpAssortNest
