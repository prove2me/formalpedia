-- Prove2me | Theorems.hex_b1.hex_fc.Thm_MmsApsXos_theorem_B_1
-- name    : MmsApsXos.theorem_B_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:25:36.922215+00:00
-- url     : https://prove2.me/theorems/b1fc2ef6-808f-54cd-9173-d9a72303f1da
-- title:
--   Algorithm 3 gives every agent value ≥ α w.p. ≥ 1 − 1/n (corrected: threshold a ∈ [α, α*))
-- statement:
--   Let $\alpha\in[1/4,\alpha^*)$, $\alpha^*\approx0.2767738$ the solution of $\frac{(12\alpha-3)\ln(3\alpha)}{1-3\alpha}=\frac{3\ln3}2-2$. There is $n_\alpha$ such that for all $n\ge n_\alpha$ there are $c,D>0$ and an acceptability threshold $a\in[\alpha,\alpha^*)$ such that after running Algorithm 3 with threshold $a$ on $n$ agents with XOS valuations, normal-form APS-partitions of entitlement $1/n$ and small items, with probability at least $1-1/n$ every agent $i$ has $v_i(Q^n_i)\ge\alpha$.
--
--   Differences from the source:
--   - correction: Algorithm 3 run (at the acceptability threshold α of Lemma B.1) → Algorithm 3 run at a threshold a ∈ [α, α*) chosen with c, D; reason: at threshold α the paper proves only v_i(Q^n_i) ≥ α − D/(c(cn−1)) (Claim B.2, p. 39), and stealing can take an agent below α; the proofs of Theorems C.4/C.6 (pp. 49, 52) run Algorithm 3 at α' = α + (ρ−α)/2 to absorb that loss; excluded: none of the conclusion, only the run's parameter is chosen
--   - reading: APS-partitions satisfying Lemma A.2 → also small items v_i(e) < α; reason: standing assumption of Appendices B–C (Claim A.1, p. 33)
--   - reading: there exist values of c, D > 0 → ∃ a, c, D depending only on n, chosen before the instance; reason: the paper chooses them as functions of n (pp. 49, 52)
--   - reading: an APS partition satisfying Lemma A.2 (v(S) = v_S(S) for a linear v_S on S) → normal-form APS-partition with v additive on the subsets of each support set; reason: the proofs use exactly this ("v_j acts like an additive function on all S_j", p. 37; Lemma A.4, p. 23)
--   - encoding: with probability at least 1 − 1/n → the PMF of the trajectory gives the event outer measure ≥ ENNReal.ofReal(1 − 1/n); reason: Lean convention for probabilities in [0, ∞]
--   - encoding: running Algorithm 3 (ties in the sort, Lemma A.3 sub-bundles and Algorithm 4's sort order unspecified) → the bound holds for every resolution of these choices meeting AChoices.Valid; a failed step (β below the threshold) gives the picked agent ∅; reason: the paper's algorithm leaves the choices open; covering all of them is its 'for every run', and an agent with ∅ fails the success event as in the paper
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem B.1, p. 36

import Mathlib
import Definitions.hex_38.hex_3f.Def_MmsApsXos_Algorithm3

namespace MmsApsXos

/-- **Theorem B.1** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem B.1,
p. 36), corrected. Let `α ∈ [1/4, α*)`, `α*` the solution of
`(12α − 3) ln(3α)/(1 − 3α) = 3 ln 3/2 − 2` (`α* ≈ 0.2767738`). There is `n_α` such that for all
`n ≥ n_α` there are values `c, D > 0` **and an acceptability threshold `a ∈ [α, α*)` for
Algorithm 3** such that after running Algorithm 3 on `n` agents with APS-partitions satisfying
Lemma A.2, with probability at least `1 − 1/n` every agent has `v_i(Q^n_i) ≥ α`.

**Formalization Note.** Standing assumptions of Appendix B (p. 33): XOS valuations on `Fin m`,
each agent's APS-partition (entitlement `1/n`) in the normal form of Lemma A.2, small items
`v_i(e) < α` (Claim A.1). `c, D, a` depend only on `n` (chosen before the instance). The run law
is `alg3Law` (threshold `a`, Lemma B.1 distributions); the bound holds for every resolution of
the choices the paper leaves open (`AChoices.Valid`). Correction: run at threshold `α`, the paper
only obtains `v_i(Q^n_i) ≥ α − D/(c(cn−1))` (Claim B.2, p. 39); the proofs of Theorems C.4/C.6
(pp. 49, 52) run Algorithm 3 at the larger threshold `α' = α + (ρ − α)/2`, which is what the
existential threshold `a` expresses. -/
theorem theorem_B_1 (αs : ℝ)
    (hαs : (12 * αs - 3) * Real.log (3 * αs) / (1 - 3 * αs) = 3 * Real.log 3 / 2 - 2)
    (α : ℝ) (hα : 1 / 4 ≤ α) (hααs : α < αs) :
    ∃ nα : ℕ, ∀ n : ℕ, nα ≤ n → ∃ a c D : ℝ, α ≤ a ∧ a < αs ∧ 0 < c ∧ 0 < D ∧
      ∀ (m : ℕ) (v : Fin n → Finset (Fin m) → ℝ), (∀ i, DSICHardRev.IsXOS (v i)) →
      ∀ lam : Fin n → Finset (Fin m) → ℝ,
        (∀ i, IsNormalAPSPartition Finset.univ (v i) (1 / (n : ℝ)) (lam i)) →
        (∀ i, SmallItems Finset.univ (v i) α) →
        ∀ ch : AChoices n m, ch.Valid v lam a →
          ENNReal.ofReal (1 - 1 / (n : ℝ)) ≤
            (alg3Law v lam a c D ch).toOuterMeasure
              {ω | ∀ i, α ≤ v i ((ω (Fin.last n)).bundle i)} := by sorry

end MmsApsXos
