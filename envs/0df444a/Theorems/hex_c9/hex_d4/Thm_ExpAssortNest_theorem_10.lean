-- Prove2me | Theorems.hex_c9.hex_d4.Thm_ExpAssortNest_theorem_10
-- name    : ExpAssortNest.theorem_10
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:26:14.309457+00:00
-- url     : https://prove2.me/theorems/c9d46dbc-1daa-58f5-9960-4742afe8b73d
-- title:
--   Theorem 10 — Algorithm 2 recovers the nests without outside option, up to singleton nests
-- statement:
--   Let $S$ be the Section 3 design and a Nested Logit model (6) without outside option satisfy Assumptions 1 and 4. Run Algorithm 2 on the exact boost factors, processing the design in any order. Then (1) $E[i,j]=\mathbf 1(N(i)=N(j))$ for every $i\neq j$ not both in singleton nests; (2) every off-diagonal entry is $0$ or $1$ (when $|N(i)|=|N(j)|=1$, $E[i,j]$ may be $1$); (3) this does not affect the induced choice function: any model with the same item weights whose partition agrees with $\mathcal N$ on every pair not consisting of two singleton-nest items, keeping $\lambda_N$ and $v_N$ on the nests of $\mathcal N$ and putting $\lambda=1$ on every new group, has the same choice probabilities (6) on every assortment.
--
--   Differences from the source:
--   - generalization: the algorithm runs `for S ∈ S` in an unspecified order → any list whose members are exactly the design's assortments (any order, repetitions allowed); reason: every processing order of the design is one such list, so the source's run is an instance
--   - reading: (but this does not affect the correctness of the induced choice function φ(i,S)) → clause (3): every regrouping of the singleton-nest items into nests with λ = 1, other nests and parameters unchanged, gives the same φ of (6) for all i, S; reason: the paper's explanation (p. 18) is that a merged nest of singletons with λ = 1 acts as singletons (Assumption 1)
--   - encoding: items [n] = {1,…,n}, outside option 0, digit positions ℓ = 1..L, digits 0..b−1, adjacency entries in {0, 1, null} → Fin n, none : Option (Fin n), Fin L, Fin b, Option Bool (none = null); reason: Lean convention; same instances
--   - encoding: λ_N = 0 nests carry a nest-level preference weight v_N (positivity implicit: it is a preference weight) → field vNest_pos: v_N > 0 for nests with λ_N = 0; reason: only excludes v_N ≤ 0, for which φ(·,[n]) is not a probability or BF(i,S) divides by 0
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Theorem 10, p. 18

import Mathlib
import Definitions.hex_64.hex_b3.Def_ExpAssortNest_Design
import Definitions.hex_6d.hex_d7.Def_ExpAssortNest_NestedLogit
import Definitions.hex_bb.hex_4f.Def_ExpAssortNest_NestedLogitNoOutside
import Definitions.hex_fd.hex_17.Def_ExpAssortNest_BoostFactor
import Definitions.hex_37.hex_2f.Def_ExpAssortNest_Identifiability
import Definitions.hex_66.hex_4f.Def_ExpAssortNest_GeneralPosition
import Definitions.hex_fe.hex_15.Def_ExpAssortNest_Algorithm1
import Definitions.hex_ee.hex_b6.Def_ExpAssortNest_Algorithm2

namespace ExpAssortNest

/-- **Theorem 10** (Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest
Identification, arXiv:2602.16137v2, Theorem 10, p. 18). Let `S` be the Section 3 design and
suppose the true market shares of the model (6) without outside option are observed for all
`S ∈ S ∪ {[n]}` and `i ∈ S`. Under Assumptions 1 and 4, the matrix `E` returned by Algorithm 2
satisfies `E[i, j] = 1(N(i) = N(j))` for all `i ≠ j`, except when `|N(i)| = |N(j)| = 1`, where
`E[i, j]` may be `1`; this does not affect the correctness of the induced choice function.

**Formalization Note.**
* Clause 1: the exact identity for every pair `i ≠ j` that are not both in singleton nests.
* Clause 2: every off-diagonal entry is `0` or `1` (not null), in particular in the singleton case.
* Clause 3 (reading of the parenthetical): any model `M'` with the same item weights whose
  partition agrees with `𝒩` on every pair not consisting of two singleton-nest items (so its
  nests are the non-singleton nests of `M` plus an arbitrary grouping of the singleton-nest
  items), keeping `λ` and `v_N` on nests of `M` and putting `λ = 1` on each new group, has
  the same choice probabilities (6) on every assortment.
* `order` is any list whose members are exactly the design's assortments; Algorithm 2 runs both
  loops over it. -/
theorem theorem_10 {n L b : ℕ} (σ : Fin n → Fin L → Fin b) (hσ : IsEncoding σ)
    (M : NestedLogit n) (h1 : M.Identifiable) (h4 : M.GeneralPosition (design σ))
    (order : List (Finset (Fin n))) (horder : ∀ S, S ∈ order ↔ S ∈ design σ) :
    (∀ i j : Fin n, i ≠ j → ¬ ((M.nest i).card = 1 ∧ (M.nest j).card = 1) →
      algorithm2 M.bfNo order i j = some (decide (M.nest i = M.nest j))) ∧
    (∀ i j : Fin n, i ≠ j → algorithm2 M.bfNo order i j ≠ none) ∧
    (∀ M' : NestedLogit n, M'.v = M.v →
      (∀ i j : Fin n, ¬ ((M.nest i).card = 1 ∧ (M.nest j).card = 1) →
        (M'.nest i = M'.nest j ↔ M.nest i = M.nest j)) →
      (∀ N ∈ M'.P.parts, (N ∈ M.P.parts → M'.lam N = M.lam N ∧ M'.vNest N = M.vNest N) ∧
        (N ∉ M.P.parts → M'.lam N = 1)) →
      ∀ (i : Fin n) (S : Finset (Fin n)), M'.phiNo i S = M.phiNo i S) := by sorry

end ExpAssortNest
