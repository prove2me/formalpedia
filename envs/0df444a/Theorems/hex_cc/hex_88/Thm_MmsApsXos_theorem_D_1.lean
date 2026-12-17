-- Prove2me | Theorems.hex_cc.hex_88.Thm_MmsApsXos_theorem_D_1
-- name    : MmsApsXos.theorem_D_1
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:30:08.860041+00:00
-- url     : https://prove2.me/theorems/cc8885df-be4f-5a4d-8003-f9ac7f3f7d8e
-- title:
--   Algorithm 5 in case 4 succeeds for U3 and preserves U2's average value
-- statement:
--   Let $\rho\approx0.2767738$ (the root below $1/3$ of $2(12\rho-3)\ln(3\rho)=(1-3\rho)(3\ln3-4)$) and $\alpha\in[3/11,\rho)$. There is $n_\alpha$ such that for all $n_4\ge n_\alpha$ there are $C,D>0$ such that, on every case-4 instance with $n_4=|U_2\cup U_3|$, after running Algorithm 5 (threshold $\alpha$), with probability at least $\frac12-\frac1{2n_4}$: (1) every $i\in U_3$ receives $Q^{|U_3|}_i$ with $v_i(Q^{|U_3|}_i)\ge\alpha-\frac{2\ln^6n_4}{\sqrt{n_4}}$; (2) $\frac1{|U_2|}\sum_{j\in U_2}\hat\beta^{|U_3|}_j\ge1-\frac{16\alpha\varepsilon_4}{3(1-\varepsilon_4)(\rho-\alpha)}$, $\varepsilon_4=60\varepsilon'_4$.
--
--   Differences from the source:
--   - reading: ρ satisfying 2(12ρ−3)ln(3ρ) = (1−3ρ)(3 ln 3 − 4) → the same equation together with ρ < 1/3; reason: the equation also has the degenerate root ρ = 1/3 (both sides vanish); the paper means the root ρ ≈ 0.2767738 (p. 4; Theorem B.1's α*, whose defining fraction excludes 1/3)
--   - reading: case 4 of Lemma D.1 with ε'₄ ≤ 1/240, the matching M1 allocated, APS-partitions of the residual instance and those of Claim D.2 → hypotheses: case 4 of the big-item graph at α with 0 < ε'₄ ≤ 1/240; U3's normal-form APS-partitions of W2 ∪ W3 (entitlement 1/n4) and U2's of W3 (entitlement 1/(|U2|−|W2|)); reason: the standing setup of Section D.3 (p. 57, Claim D.2) written as explicit hypotheses
--   - reading: running Algorithm 5 with parameters C, D (values not stated) → ∃ C, D > 0 depending only on n4, chosen before the instance; reason: the proof picks them as functions of n4 ('one can pick values of c, D, ε in Algorithm 5', p. 60)
--   - reading: ∆_i(S_i) in Algorithm 5 → summed over the other agents of U3; reason: the paper filters dangerous bundles only for agents from U3 (p. 58)
--   - reading: an APS partition satisfying Lemma A.2 (v(S) = v_S(S) for a linear v_S on S) → normal-form APS-partition with v additive on the subsets of each support set; reason: the proofs use exactly this ("v_j acts like an additive function on all S_j", p. 37; Lemma A.4, p. 23)
--   - encoding: with probability at least 1 − 1/n → the PMF of the trajectory gives the event outer measure ≥ ENNReal.ofReal(1 − 1/n); reason: Lean convention for probabilities in [0, ∞]
--   - encoding: running Algorithm 3 (ties in the sort, Lemma A.3 sub-bundles and Algorithm 4's sort order unspecified) → the bound holds for every resolution of these choices meeting AChoices.Valid; a failed step (β below the threshold) gives the picked agent ∅; reason: the paper's algorithm leaves the choices open; covering all of them is its 'for every run', and an agent with ∅ fails the success event as in the paper
-- source:
--   Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem D.1, p. 58

import Mathlib
import Definitions.hex_10.hex_ed.Def_MmsApsXos_Algorithm5
import Definitions.hex_65.hex_33.Def_MmsApsXos_Bipartite

namespace MmsApsXos

/-- **Theorem D.1** (Feige and Grinberg, On MMS, APS and XOS, arXiv:2605.08859v1, Theorem D.1,
p. 58). Let `ρ` satisfy `2(12ρ − 3) ln(3ρ) = (1 − 3ρ)(3 ln 3 − 4)`. For every `α ∈ [3/11, ρ)`
there is `n_α` such that for all `n4 ≥ n_α`: after running Algorithm 5, with probability at least
`1/2 − 1/(2n4)`,
1. every agent `i ∈ U3` receives `Q^{|U3|}_i` with `v_i(Q^{|U3|}_i) ≥ α − 2 ln⁶ n4 / √n4`;
2. the remaining values `β̂^{|U3|}_j = ∑ λ̂_j(Ŝ_j)·v_j(Ŝ^{|U3|}_j)` of the agents `j ∈ U2`
   satisfy `(1/|U2|) ∑_{j ∈ U2} β̂^{|U3|}_j ≥ 1 − 16αε₄/(3(1 − ε₄)(ρ − α))`.

**Formalization Note.** Case-4 setting of Section D.3 (p. 57): XOS valuations on `Fin m`; case 4
of Lemma 2.1 holds for the big-item graph (`v_i(e) ≥ α`) with `0 < ε'₄ ≤ 1/240`, `ε₄ = 60ε'₄`;
`n4 = |U2 ∪ U3|`; each `i ∈ U3` has an APS-partition of `W2 ∪ W3` with entitlement `1/n4` and
each `j ∈ U2` the APS-partition `Ŝ_j` of `W3` with entitlement `1/(|U2| − |W2|)` of Claim D.2,
all in the normal form of Lemma A.2. Algorithm 5 runs at threshold `α` with parameters `C, D`;
"one can pick values of c, D" (p. 60) is read as `∃ C D > 0` depending only on `n4`. The bound
holds for every valid resolution of the open choices. `ρ < 1/3` selects the root
`≈ 0.2767738` (p. 4) over the degenerate root `1/3`. -/
theorem theorem_D_1 (ρ : ℝ)
    (hρ : 2 * (12 * ρ - 3) * Real.log (3 * ρ) = (1 - 3 * ρ) * (3 * Real.log 3 - 4))
    (hρ3 : ρ < 1 / 3) (α : ℝ) (hα : 3 / 11 ≤ α) (hαρ : α < ρ) :
    ∃ nα : ℕ, ∀ N : ℕ, nα ≤ N → ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ (n m : ℕ) (v : Fin n → Finset (Fin m) → ℝ), (∀ i, DSICHardRev.IsXOS (v i)) →
      ∀ ε' : ℝ, 0 < ε' → ε' ≤ 1 / 240 →
      ∀ (U1 U2 U3 : Finset (Fin n)) (W1 W2 W3 : Finset (Fin m)),
        IsCase4 (bigItemGraph v α) ε' U1 U2 U3 W1 W2 W3 → (U2 ∪ U3).card = N →
      ∀ lam : Fin n → Finset (Fin m) → ℝ,
        (∀ i ∈ U3, IsNormalAPSPartition (W2 ∪ W3) (v i) (1 / (N : ℝ)) (lam i)) →
        (∀ j ∈ U2, IsNormalAPSPartition W3 (v j)
          (1 / ((U2.card : ℝ) - (W2.card : ℝ))) (lam j)) →
        ∀ ch : AChoices n m, ch.Valid v lam α →
          ENNReal.ofReal (1 / 2 - 1 / (2 * (N : ℝ))) ≤
            (alg5Law v lam U2 U3 W3 α C D ch).toOuterMeasure
              {ω | (∀ i ∈ U3, α - 2 * Real.log N ^ 6 / Real.sqrt N ≤
                      v i ((ω (Fin.last U3.card)).bundle i)) ∧
                   1 - 16 * α * (60 * ε') / (3 * (1 - 60 * ε') * (ρ - α)) ≤
                      1 / (U2.card : ℝ) *
                        ∑ j ∈ U2, remVal (v j) (lam j) ((ω (Fin.last U3.card)).filt j)} := by sorry

end MmsApsXos
