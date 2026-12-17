-- Prove2me | Theorems.hex_d0.hex_1b.Thm_MmsApsXos_corollary_D_1
-- name    : MmsApsXos.corollary_D_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:23:07.367487+00:00
-- url     : https://prove2.me/theorems/d01b7155-d18c-5ff9-a700-74ed1b0c704e
-- title:
--   Case 4: an allocation of W3 to U3 at α keeping U2's average value
-- statement:
--   Let $\rho\approx0.2767738$ and $\alpha\in[3/11,\rho)$. There is $n_\alpha$ such that on every case-4 instance with $n_4=|U_2\cup U_3|\ge n_\alpha$ there is an allocation of some items of $W_3$ to the agents of $U_3$ (pairwise disjoint $Q_i\subseteq W_3$) such that (1) $v_i(Q_i)\ge\alpha$ for every $i\in U_3$; (2) $\frac1{|U_2|}\sum_{j\in U_2}\sum\hat\lambda_j(\hat S_j)v_j(\hat S_j\setminus\bigcup_{i\in U_3}Q_i)\ge1-\frac{16(\rho+\alpha)\varepsilon_4}{3(1-\varepsilon_4)(\rho-\alpha)}$.
--
--   Differences from the source:
--   - reading: ρ satisfying 2(12ρ−3)ln(3ρ) = (1−3ρ)(3 ln 3 − 4) → the same equation together with ρ < 1/3; reason: the equation also has the degenerate root ρ = 1/3 (both sides vanish); the paper means the root ρ ≈ 0.2767738 (p. 4; Theorem B.1's α*, whose defining fraction excludes 1/3)
--   - reading: case 4 of Lemma D.1 with ε'₄ ≤ 1/240, the matching M1 allocated, APS-partitions of the residual instance and those of Claim D.2 → hypotheses: case 4 of the big-item graph at α with 0 < ε'₄ ≤ 1/240; U3's normal-form APS-partitions of W2 ∪ W3 (entitlement 1/n4) and U2's of W3 (entitlement 1/(|U2|−|W2|)); reason: the standing setup of Section D.3 (p. 57, Claim D.2) written as explicit hypotheses
--   - reading: an APS partition satisfying Lemma A.2 (v(S) = v_S(S) for a linear v_S on S) → normal-form APS-partition with v additive on the subsets of each support set; reason: the proofs use exactly this ("v_j acts like an additive function on all S_j", p. 37; Lemma A.4, p. 23)
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Corollary D.1, p. 58

import Mathlib
import Definitions.hex_b7.hex_af.Def_MmsApsXos_NormalForm
import Definitions.hex_65.hex_33.Def_MmsApsXos_Bipartite

namespace MmsApsXos

/-- **Corollary D.1** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1,
Corollary D.1, p. 58). Let `ρ` satisfy `2(12ρ − 3) ln(3ρ) = (1 − 3ρ)(3 ln 3 − 4)`. For every
`α ∈ [3/11, ρ)` there is `n_α` such that for all `n4 ≥ n_α` there is an allocation of some of
the items `W3` among the agents `U3` such that
1. every agent `i ∈ U3` receives a bundle `Q_i` with `v_i(Q_i) ≥ α`;
2. `β̂_j = ∑ λ̂_j(Ŝ_j)·v_j(Ŝ_j \ ⋃_{i ∈ U3} Q_i)` satisfies
   `(1/|U2|) ∑_{j ∈ U2} β̂_j ≥ 1 − 16(ρ + α)ε₄/(3(1 − ε₄)(ρ − α))`.

**Formalization Note.** Case-4 setting of Section D.3 as in Theorem D.1 (big-item graph at `α`,
`0 < ε'₄ ≤ 1/240`, `ε₄ = 60ε'₄`, `n4 = |U2 ∪ U3|`, normal-form APS-partitions of `W2 ∪ W3`
(entitlement `1/n4`) for `U3` and of `W3` (entitlement `1/(|U2| − |W2|)`) for `U2`). An allocation
of some of `W3` among `U3` is a family `Q` of pairwise disjoint subsets of `W3` indexed by `U3`.
`ρ < 1/3` selects the root `≈ 0.2767738` (p. 4). -/
theorem corollary_D_1 (ρ : ℝ)
    (hρ : 2 * (12 * ρ - 3) * Real.log (3 * ρ) = (1 - 3 * ρ) * (3 * Real.log 3 - 4))
    (hρ3 : ρ < 1 / 3) (α : ℝ) (hα : 3 / 11 ≤ α) (hαρ : α < ρ) :
    ∃ nα : ℕ, ∀ (n m : ℕ) (v : Fin n → Finset (Fin m) → ℝ), (∀ i, DSICHardRev.IsXOS (v i)) →
      ∀ ε' : ℝ, 0 < ε' → ε' ≤ 1 / 240 →
      ∀ (U1 U2 U3 : Finset (Fin n)) (W1 W2 W3 : Finset (Fin m)),
        IsCase4 (bigItemGraph v α) ε' U1 U2 U3 W1 W2 W3 → nα ≤ (U2 ∪ U3).card →
      ∀ lam : Fin n → Finset (Fin m) → ℝ,
        (∀ i ∈ U3, IsNormalAPSPartition (W2 ∪ W3) (v i)
          (1 / ((U2 ∪ U3).card : ℝ)) (lam i)) →
        (∀ j ∈ U2, IsNormalAPSPartition W3 (v j)
          (1 / ((U2.card : ℝ) - (W2.card : ℝ))) (lam j)) →
        ∃ Q : Fin n → Finset (Fin m), (∀ i ∈ U3, Q i ⊆ W3) ∧
          (∀ i ∈ U3, ∀ i' ∈ U3, i ≠ i' → Disjoint (Q i) (Q i')) ∧
          (∀ i ∈ U3, α ≤ v i (Q i)) ∧
          1 - 16 * (ρ + α) * (60 * ε') / (3 * (1 - 60 * ε') * (ρ - α)) ≤
            1 / (U2.card : ℝ) *
              ∑ j ∈ U2, ∑ S, lam j S * v j (S \ U3.biUnion Q) := by sorry

end MmsApsXos
