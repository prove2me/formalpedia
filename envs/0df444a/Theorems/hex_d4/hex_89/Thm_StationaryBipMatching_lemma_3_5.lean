-- Prove2me | Theorems.hex_d4.hex_89.Thm_StationaryBipMatching_lemma_3_5
-- name    : StationaryBipMatching.lemma_3_5
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-16T19:30:39.210487+00:00
-- url     : https://prove2.me/theorems/d489de3a-861e-53d7-bdf2-6af02ec73073
-- title:
--   Lemma 3.5 — Algorithm 1 beats 1 − 1/e when non-hard types carry an ε fraction of the LP gain
-- statement:
--   There is a boost function $b$ for which Observations 3.1–3.3 hold (continuous and strictly increasing on $[0,\infty)$, $b(0)=0$, and $\mathrm{ALG}_j\ge(1-1/e+b(\varepsilon))\,\mathrm{LP\text{-}Gain}_j$ for every $\varepsilon\in(0,0.1)$ and every online type $j$ in Case 1, 2 or 3) such that for every $\varepsilon\in(0,0.1)$ and $\varepsilon'>0$ with $b(\varepsilon')=2\varepsilon$ there is $c(\varepsilon)>0$ with the following property. For every instance and optimal (TLPon) solution $x$, if $H_\varepsilon$ is the set of $\varepsilon$-hard online types (Definition 3.4, with this $\varepsilon'$) and $\mathrm{LP\text{-}Gain}_{J\setminus H_\varepsilon}\ge\varepsilon\,\mathrm{LP\text{-}Gain}_J$, then Algorithm 1 (with $x$) achieves stationary reward at least $(1-1/e+c(\varepsilon))\,\mathrm{LP\text{-}Gain}_J$.
--
--   Differences from the source:
--   - reading: b, "a continuous, increasing function b(·) with b(0) = 0" for which Observations 3.1–3.3 hold, and ε' := b⁻¹(2ε) → ∃ b with IsValidBoost (continuous and strictly increasing on [0,∞), b(0) = 0, and the conclusions of Observations 3.1–3.3 with this b), then every ε' > 0 with b(ε') = 2ε; reason: the paper fixes one such b (p. 11, "we can of course assume Observations 3.1–3.3 hold with the same continuous boost function b(·)") and hardness is relative to it; b⁻¹ needs strict monotonicity; Proposition 3.7 is stated for every such b so the two combine for Theorem 1.1
--   - reading: ε (range not restated in the lemma) → ε ∈ (0, 0.1); reason: the range of the Observations the hardness notion is built from (pp. 10–11) and of the proof (Appendix D.2)
--   - reading: Definition 3.4 (i) ∃ r_j …; (ii) for S_j built from r_j … → ∃ r_j ≥ 0 satisfying (i) and (ii) together; reason: (ii) refers to the r_j of (i)
--   - reading: Gain(ALG) = liminf_t ALG[0,t]/t, "expected long-term average reward" → the published averageReward, liminf_t t⁻¹·E[reward on [0,t]]; reason: the paper calls the objective the expected long-term average reward
--   - reading: x, the optimal (TLPon) solution Algorithm 1 solves for → any optimal (TLPon) solution x passed as a hypothesis; reason: Algorithm 1 uses whichever optimal solution its LP solve returns
--   - reading: sort by decreasing r_{i,j}; match to a proposing node of maximum reward → ties broken by type index then arrival order; the first proposer in that order; reason: the paper leaves ties unspecified; every tie rule gives the same reward
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Lemma 3.5, p. 11; Definition 3.4, p. 11

import Definitions.hex_1c.hex_3a.Def_StationaryBipMatching_Proposals

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal

namespace StationaryBipMatching

open DynStochMatching.Reward

/-- **Lemma 3.5** (AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, Lemma 3.5, p. 11). If `H_ε` denotes the set of ε-hard online
types and `LP-Gain_{J∖H_ε} ≥ ε·LP-Gain_J`, then Algorithm 1 achieves stationary reward at least
`(1 − 1/e + c(ε))·LP-Gain_J` for some constant `c(ε) > 0`.

Formalization Note: ε-hardness (Definition 3.4) depends on the boost function `b` of
Observations 3.1–3.3 through `ε' = b⁻¹(2ε)`. The paper fixes one continuous increasing `b` with
`b(0) = 0` for which Observations 3.1–3.3 hold (p. 11), so the lemma asserts such a `b`
(`IsValidBoost`: continuous, strictly increasing on `[0,∞)`, `b(0) = 0`, and the conclusions of
the three Observations, `ALG_j ≥ (1 − 1/e + b(ε))·LP-Gain_j` in Cases 1–3) for which it holds;
`ε ∈ (0, 0.1)` as in the Observations, and `ε' > 0` with `b(ε') = 2ε`. `c` depends on `ε` (and `ε'`) only. The LP solution `x` is the fixed optimal (TLPon)
solution of Section 3; "stationary reward" is the gain of Algorithm 1 run with it. -/
theorem lemma_3_5 : ∃ b : ℝ → ℝ, IsValidBoost b ∧ ∀ ε ε' : ℝ, 0 < ε → ε < 1 / 10 → 0 < ε' →
    b ε' = 2 * ε → ∃ c : ℝ, 0 < c ∧
      ∀ (m k : ℕ) (M : Market m k) (x : LPSol m k), M.IsTLPonOptimal x →
        M.lpGainSet x (Finset.univ \ M.hardSet x ε ε') ≥ ε * M.lpGainSet x Finset.univ →
        M.gain (M.alg1Policy x) ≥
          (((1 - 1 / Real.exp 1 + c) * M.lpGainSet x Finset.univ : ℝ) : EReal) := by sorry

end StationaryBipMatching
