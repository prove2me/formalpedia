-- Prove2me | Theorems.hex_ca.hex_2c.Thm_ExpAssortNest_proposition_6
-- name    : ExpAssortNest.proposition_6
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T22:26:14.836264+00:00
-- url     : https://prove2.me/theorems/ca2c85d1-4c24-5fa6-a414-53011d33ec66
-- title:
--   Proposition 6 — nest deductions with outside option
-- statement:
--   Suppose Assumptions 1 and 4 hold and $S\in F$. For all $i\in S$:
--   I. if $N(i)\subseteq S$ then $\mathrm{BF}(i,S)=\mathrm{BF}(0,S)$;
--   II. if $N(i)\not\subseteq S$ then $\mathrm{BF}(i,S)>\mathrm{BF}(0,S)$, and for $j\in S\setminus\{i\}$, $N(i)=N(j)$ iff $\mathrm{BF}(i,S)=\mathrm{BF}(j,S)$.
--   Deductions: if $\mathrm{BF}(i,S)=\mathrm{BF}(0,S)$ then $N(i)\neq N(k)$ for every $k\notin S$; if $j\in S$ and $\mathrm{BF}(i,S)=\mathrm{BF}(j,S)>\mathrm{BF}(0,S)$ then $N(i)=N(j)$; if $j\in S$ and $\mathrm{BF}(i,S)\neq\mathrm{BF}(j,S)$ then $N(i)\neq N(j)$.
--
--   Differences from the source:
--   - generalization: S ∈ S, the Section 3 design → S ∈ F for any finite family F of assortments on which Assumption 4 holds; reason: the statement and proof use only Assumptions 1 and 4 at S; F = design σ is the source's case
--   - encoding: items [n] = {1,…,n}, outside option 0, digit positions ℓ = 1..L, digits 0..b−1, adjacency entries in {0, 1, null} → Fin n, none : Option (Fin n), Fin L, Fin b, Option Bool (none = null); reason: Lean convention; same instances
--   - encoding: λ_N = 0 nests carry a nest-level preference weight v_N (positivity implicit: it is a preference weight) → field vNest_pos: v_N > 0 for nests with λ_N = 0; reason: only excludes v_N ≤ 0, for which φ(·,[n]) is not a probability or BF(i,S) divides by 0
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Proposition 6, p. 13

import Mathlib
import Definitions.hex_6d.hex_d7.Def_ExpAssortNest_NestedLogit
import Definitions.hex_fd.hex_17.Def_ExpAssortNest_BoostFactor
import Definitions.hex_37.hex_2f.Def_ExpAssortNest_Identifiability
import Definitions.hex_66.hex_4f.Def_ExpAssortNest_GeneralPosition

namespace ExpAssortNest

/-- **Proposition 6** (Nest Deductions with Outside Option; Yu, Ma and Zhao, Experimental
Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Proposition 6,
p. 13). Suppose Assumptions 1 and 4 hold and take any `S ∈ S`. For all `i ∈ S`:
I. if `N(i) ⊆ S` then `BF(i, S) = BF(0, S)`;
II. if `N(i) ⊈ S` then `BF(i, S) > BF(0, S)`, and for `j ∈ S \ {i}`, `N(i) = N(j)` iff
`BF(i, S) = BF(j, S)`.
Therefore: if `i ∈ S` and `BF(i, S) = BF(0, S)` then `N(i) ≠ N(k)` for all `k ∉ S`; if
`i, j ∈ S` and `BF(i, S) = BF(j, S) > BF(0, S)` then `N(i) = N(j)`; if `i, j ∈ S` and
`BF(i, S) ≠ BF(j, S)` then `N(i) ≠ N(j)`.

**Formalization Note.** `S` ranges over an arbitrary finite family `F` of assortments on which
Assumption 4 holds (the paper's `F` is the Section 3 design; the proof uses only Assumptions 1
and 4 at `S`). The outside option is `none`; `M.bf S x = BF(x, S)`. All five conclusions are
stated for every `i ∈ S`. -/
theorem proposition_6 {n : ℕ} (M : NestedLogit n) (F : Finset (Finset (Fin n)))
    (h1 : M.Identifiable) (h4 : M.GeneralPosition F) (S : Finset (Fin n)) (hS : S ∈ F) :
    ∀ i ∈ S,
      (M.nest i ⊆ S → M.bf S (some i) = M.bf S none) ∧
      (¬ M.nest i ⊆ S → M.bf S none < M.bf S (some i) ∧
        ∀ j ∈ S, j ≠ i → (M.nest i = M.nest j ↔ M.bf S (some i) = M.bf S (some j))) ∧
      (M.bf S (some i) = M.bf S none → ∀ k, k ∉ S → M.nest i ≠ M.nest k) ∧
      (∀ j ∈ S, M.bf S (some i) = M.bf S (some j) → M.bf S none < M.bf S (some i) →
        M.nest i = M.nest j) ∧
      (∀ j ∈ S, M.bf S (some i) ≠ M.bf S (some j) → M.nest i ≠ M.nest j) := by sorry

end ExpAssortNest
