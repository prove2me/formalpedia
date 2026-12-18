-- Prove2me | Theorems.hex_aa.hex_29.Thm_PersuadeLearn_example_3
-- name    : PersuadeLearn.example_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-17T21:00:26.936981+00:00
-- url     : https://prove2.me/theorems/aa29f492-5b08-5ae2-b2f3-5c24844432c7
-- title:
--   Example 3 (corrected: interval-utility computation) — without Blackwell preservation no interval policy is optimal
-- statement:
--   Take $T=2$, $w_1=1$, $w_2=\frac34$, $l=\frac23$, $\mu_1=\frac17\delta_{1/3}+\frac27\delta_{1/2}+\frac47\delta_{3/4}$ and any probability kernel $\sigma_1$ with $\sigma_1(\frac12)=\frac12\delta_1+\frac12\delta_0$, $\sigma_1(\frac13)=\delta_{1/3}$, $\sigma_1(\frac34)=\delta_{3/4}$. Then (a) the martingale is not Blackwell order preserving; (b) every interval policy earns at most $\frac67$, and some interval policy earns exactly $\frac67$; (c) the policy $\nu_1=\frac17\delta_{1/3}+\frac47\delta_{3/4}$, $\mu_2=\frac17\delta_0+\frac17\delta_1$, $\nu_2=\frac1{14}\delta_0+\frac17\delta_1$ is feasible and earns $\frac78>\frac67$; (d) no interval stopping rule is optimal for the sender.
--
--   Differences from the source:
--   - correction: interval utility (1/4)(1 − β)6/7 + (3/4)((1 − β)6/7 + β·13/14) = 6/7 − 9β/56, with ν_2^β = β(1/14 δ_0 + 1/7 δ_{1/3} + 4/7 δ_{3/4} + 1/7 δ_1) ("δ14" for δ_1) → only the claims are stated: the maximal interval utility is 6/7 (attained at β = 0) and the alternative earns 7/8; reason: ν_2^β is not the greedy measure of μ_2^β: the greedy mass is β for β ≤ 1/2 and (12β + 1)/14 for β ≥ 1/2, so the interval utility is 6/7 − 3β/28, resp. 6/7 + 3/56 − 3β/14; the maximum 6/7 at β = 0 is unchanged
--   - reading: "the kernel is not Blackwell-order preserving" → the martingale is not Blackwell order preserving: no version of σ_1 is (Definition 1, footnote 6); reason: σ_1 is determined only at the three atoms
--   - encoding: σ given at 1/2, 1/3, 3/4 → every probability kernel with these three values; reason: only these points carry mass
--   - encoding: interval policies → (b) in the mass-elimination formulation, (d) for interval stopping rules of problem (2); reason: Lemma 1 connects the two
-- source:
--   Arieli, Babichenko, Shaiderman and Shi, Persuading while Learning, arXiv:2407.13964v1, Example 3, pp. 17–18 (PDF 17–18)

import Mathlib
import Definitions.hex_ee.hex_84.Def_PersuadeLearn_BlackwellPreserving
import Definitions.hex_13.hex_60.Def_PersuadeLearn_Interval
import Definitions.hex_16.hex_07.Def_PersuadeLearn_Example3

open MeasureTheory ProbabilityTheory

namespace PersuadeLearn

/-- Example 3 (arXiv:2407.13964v1, Example 3, pp. 17–18 (PDF 17–18)). The Blackwell order
preserving hypothesis of Theorem 1 cannot be dropped. In the two-period model with `w_1 = 1`,
`w_2 = 3/4`, `l = 2/3`, `μ_1 = (1/7) δ_{1/3} + (2/7) δ_{1/2} + (4/7) δ_{3/4}` and
`σ(1/2) = ½ δ_1 + ½ δ_0`, `σ(1/3) = δ_{1/3}`, `σ(3/4) = δ_{3/4}`:
(a) the martingale is not Blackwell order preserving (no version of `σ` is);
(b) every interval policy earns at most `6/7`, and `6/7` is attained by an interval policy;
(c) the policy `ν = (1/7) δ_{1/3} + (4/7) δ_{3/4}`, followed by `ν_2 = (1/14) δ_0 + (1/7) δ_1`
on `μ_2 = (1/7) δ_0 + (1/7) δ_1`, is feasible and earns `7/8 > 6/7`;
(d) hence no interval stopping rule is optimal for the sender.

**Formalization Note.** The printed computation of the interval utility, `6/7 − 9β/56` with
`ν_2^β` of mass `13β/14`, has slips (`ν_2^β` is not the greedy measure; the greedy mass is `β`
for `β ≤ 1/2` and `(12β + 1)/14` for `β ≥ 1/2`, giving `6/7 − 3β/28`, resp.
`6/7 + 3/56 − 3β/14`); the claims (b)–(d) are unaffected and are what is stated. -/
theorem example_3 (σ : ℕ → Kernel Belief Belief) [∀ t, IsMarkovKernel (σ t)]
    (hσ : IsEx3Kernel (σ 1)) :
    ¬ IsBlackwellPreservingMartingale ex3Prior σ 2 ∧
    (∀ μ ν : ℕ → Measure Belief, IsFeasibleSeq (2 / 3) ex3Prior σ 2 μ ν →
      IsIntervalSeq (2 / 3) 2 μ ν → seqValue 2 ex3Weights ν ≤ 6 / 7) ∧
    (∃ μ ν : ℕ → Measure Belief, IsFeasibleSeq (2 / 3) ex3Prior σ 2 μ ν ∧
      IsIntervalSeq (2 / 3) 2 μ ν ∧ seqValue 2 ex3Weights ν = 6 / 7) ∧
    (IsFeasibleSeq (2 / 3) ex3Prior σ 2 ex3AltMu ex3AltNu ∧
      seqValue 2 ex3Weights ex3AltNu = 7 / 8) ∧
    ∀ τ, IsIntervalRule (2 / 3) ex3Prior σ 2 τ →
      ¬ IsOptimalRule (2 / 3) ex3Prior σ 2 ex3Weights τ := by sorry

end PersuadeLearn
