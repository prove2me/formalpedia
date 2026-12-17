-- Prove2me | Theorems.hex_74.hex_c5.Thm_ExpAssortNest_lemma_19
-- name    : ExpAssortNest.lemma_19
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T22:08:10.837382+00:00
-- url     : https://prove2.me/theorems/74c5b4c0-c511-52a6-bdf1-e415f8453bcc
-- title:
--   Lemma 19 — nest–nest case: three independent equations identify λ_{N(i)}, λ_{N(j)}, s
-- statement:
--   Let $N(i)\neq N(j)$ be the item-level nests (item children only) of items $i,j$, siblings in the tree, and take the Section 3 design. For scales $c_i,c_j>0$ and $w_k=v_k/c_{N(k)}$: (1) for every $S\subseteq[n]$ meeting both nests,
--   $$\log\frac{P(N(i)\mid S)}{P(N(j)\mid S)}=\lambda_{N(i)}\log\sum_{k\in S\cap N(i)}w_k-\lambda_{N(j)}\log\sum_{k\in S\cap N(j)}w_k-s,\qquad s=\lambda_{N(j)}\log c_j-\lambda_{N(i)}\log c_i;$$
--   (2) if moreover $|N(i)|,|N(j)|\ge2$ and the weakened Assumption 12 holds for this pair on the design, there are $S_1,S_2,S_3\in S\cup\{[n]\}$, each meeting both nests, whose three equations are linearly independent (the $3\times3$ coefficient matrix with rows $(\log\sum_{S_r\cap N(i)}w,\,-\log\sum_{S_r\cap N(j)}w,\,-1)$ is nonsingular) for every choice of scales, so $(\lambda_{N(i)},\lambda_{N(j)},s)$ is the unique solution.
--
--   Differences from the source:
--   - generalization: 'Moreover, under Assumptions 12 and 15' (the existence part) → part (2) assumes |N(i)| ≥ 2, |N(j)| ≥ 2 and the weakened Assumption 12 (NonDegeneratePairW) for the pair N(i), N(j); Assumption 15 not assumed; part (1), the identity, is unconditional as printed; reason: the printed Assumption 12 implies the weakened one (the printed one fails whenever some S ⊇ N(i) ∪ N(j) and another S′ meets both nests partially); the printed Assumption 15 implies |N(i)|, |N(j)| ≥ 2: a singleton nest {i} lies inside the proper design assortment S_{ℓ,−σ_ℓ(j)} (σ_ℓ(i) ≠ σ_ℓ(j)) while its parent is offered only partially, and the two Assumption 15 quantities then coincide for every parameter value. So every instance of the printed lemma is covered; without the size condition the conclusion fails (for a singleton nest the first coefficient column is constant)
--   - reading: normalize c_{N(i)} = 1; third unknown λ_{N(j)} log c_{N(j)} → arbitrary scales c_i, c_j > 0, third unknown s = λ_{N(j)} log c_j − λ_{N(i)} log c_i; reason: the normalization is a gauge; with c_i = 1 this is the printed unknown
--   - reading: 'any offered assortment S', 'at least three assortments … linearly independent', 'identifiable' → any S ⊆ [n] meeting both nests; three assortments of S ∪ {[n]} meeting both nests with nonzero 3×3 determinant; uniqueness of the solution; reason: the proof's construction uses [n], S and S′ (Section B, p. 40)
--   - reading: N(i), N(j) item-level nests that are siblings → parItem i ≠ parItem j, both IsItemLevel (item children only), with a common parent node; reason: eq. (17) gives the item-level nest weight in terms of its items only
--   - generalization: a rooted tree of depth d (every leaf at depth d) → any finite rooted tree with the items as leaves (DLevelNL n m); reason: the depth-d trees are instances; the proof does not use the depth
--   - encoding: items [n] = {1,…,n}, outside option 0, digit positions ℓ = 1..L, digits 0..b−1, adjacency entries in {0, 1, null} → Fin n, none : Option (Fin n), Fin L, Fin b, Option Bool (none = null); reason: Lean convention; same instances
-- source:
--   Yu, Ma and Zhao, Experimental Assortments for Choice Estimation and Nest Identification, arXiv:2602.16137v2, Lemma 19, p. 46

import Mathlib
import Definitions.hex_64.hex_b3.Def_ExpAssortNest_Design
import Definitions.hex_07.hex_fc.Def_ExpAssortNest_DLevelModel
import Definitions.hex_9b.hex_45.Def_ExpAssortNest_NonDegeneracy

namespace ExpAssortNest

/-- **Lemma 19** (Nest–Nest case; Yu, Ma and Zhao, Experimental Assortments for Choice Estimation
and Nest Identification, arXiv:2602.16137v2, Lemma 19, p. 46). Let `N(i) ≠ N(j)` be
the item-level nests of items `i` and `j`, siblings in the tree. For any offered assortment `S`,
`log[P(N(i) | S) / P(N(j) | S)]` is a linear expression in the unknowns
`λ_{N(i)}, λ_{N(j)}, s`, with known coefficients `log ∑_{k ∈ S ∩ N(i)} w_k` and
`−log ∑_{k ∈ S ∩ N(j)} w_k` and `−1`; with the design `S` of Section 3 there are three
assortments whose three equations are linearly independent, so the unknowns are identifiable.

**Formalization Note.**
* Scales `c_i = c_{N(i)} > 0`, `c_j = c_{N(j)} > 0` are arbitrary; `w_k = v_k / c_{N(k)}`; the
  third unknown is `s = λ_{N(j)} log c_j − λ_{N(i)} log c_i` (the paper normalizes `c_i = 1`, so
  `s = λ_{N(j)} log c_{N(j)}`).
* "Offered" means `S` meets both nests; the identity is stated for every such `S ⊆ [n]`.
* The identity (first conjunct) holds with no further hypothesis, as printed ("for any
  offered assortment S"). The existence part ("Moreover, under Assumptions 12 and 15")
  assumes `|N(i)| ≥ 2`, `|N(j)| ≥ 2` and Assumption 12 in the weakened form
  `NonDegeneratePairW` for this pair, in place of the printed Assumptions 12 and 15. The printed
  Assumption 12 implies the weakened one. The printed Assumption 15 implies `|N(i)|, |N(j)| ≥ 2`:
  a singleton nest `{i}` lies inside the proper design assortment `S_{ℓ,−σ_ℓ(j)}` (`σ_ℓ(i) ≠ σ_ℓ(j)`)
  while its parent is offered only partially, and the two quantities of Assumption 15 then
  coincide for every parameter value. So the statement covers every instance of the printed
  lemma. (For a singleton nest the first coefficient column is constant, so the conclusion
  would fail without this premise.)
* The three assortments are drawn from `S ∪ {[n]}` and each meets both nests; independence is
  `det ≠ 0` of the `3 × 3` coefficient matrix, and identifiability is uniqueness of the solution
  of the three equations, for every choice of the scales. -/
theorem lemma_19 {n m L b : ℕ} (σ : Fin n → Fin L → Fin b) (hσ : IsEncoding σ)
    (T : DLevelNL n m) (i j : Fin n) (hne : T.parItem i ≠ T.parItem j)
    (hsib : ∃ Np, T.parNode (T.parItem i) = some Np ∧ T.parNode (T.parItem j) = some Np)
    (hi : T.IsItemLevel (T.parItem i)) (hj : T.IsItemLevel (T.parItem j)) :
    (∀ ci cj : ℝ, 0 < ci → 0 < cj → ∀ S : Finset (Fin n),
      (T.leaves (T.parItem i) ∩ S).Nonempty → (T.leaves (T.parItem j) ∩ S).Nonempty →
        Real.log (T.nestProb S (T.parItem i) / T.nestProb S (T.parItem j)) =
          T.lam (T.parItem i) * Real.log (∑ k ∈ S ∩ T.leaves (T.parItem i), T.v k / ci) -
          T.lam (T.parItem j) * Real.log (∑ k ∈ S ∩ T.leaves (T.parItem j), T.v k / cj) -
          (T.lam (T.parItem j) * Real.log cj - T.lam (T.parItem i) * Real.log ci)) ∧
    (2 ≤ (T.leaves (T.parItem i)).card → 2 ≤ (T.leaves (T.parItem j)).card →
      NonDegeneratePairW T.v (design σ) (T.leaves (T.parItem i)) (T.leaves (T.parItem j)) →
     ∃ S₁ ∈ insert Finset.univ (design σ), ∃ S₂ ∈ insert Finset.univ (design σ),
      ∃ S₃ ∈ insert Finset.univ (design σ),
        (∀ S ∈ ({S₁, S₂, S₃} : Finset (Finset (Fin n))),
          (T.leaves (T.parItem i) ∩ S).Nonempty ∧ (T.leaves (T.parItem j) ∩ S).Nonempty) ∧
        ∀ ci cj : ℝ, 0 < ci → 0 < cj →
          let A : Finset (Fin n) → ℝ := fun S =>
            Real.log (∑ k ∈ S ∩ T.leaves (T.parItem i), T.v k / ci)
          let B : Finset (Fin n) → ℝ := fun S =>
            Real.log (∑ k ∈ S ∩ T.leaves (T.parItem j), T.v k / cj)
          let y : Finset (Fin n) → ℝ := fun S =>
            Real.log (T.nestProb S (T.parItem i) / T.nestProb S (T.parItem j))
          Matrix.det !![A S₁, -B S₁, -1; A S₂, -B S₂, -1; A S₃, -B S₃, -1] ≠ 0 ∧
          ∀ x₁ x₂ x₃ : ℝ,
            (∀ S ∈ ({S₁, S₂, S₃} : Finset (Finset (Fin n))), y S = x₁ * A S - x₂ * B S - x₃) →
              x₁ = T.lam (T.parItem i) ∧ x₂ = T.lam (T.parItem j) ∧
              x₃ = T.lam (T.parItem j) * Real.log cj -
                T.lam (T.parItem i) * Real.log ci) := by sorry

end ExpAssortNest
