-- Prove2me | Theorems.hex_7f.hex_25.Thm_DSDensity1246_Main_Supplement_optimal_realizable_list_learning_discrete
-- name    : DSDensity1246.Main.Supplement.optimal_realizable_list_learning_discrete
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-04T05:56:01.611616+00:00
-- url     : https://prove2.me/theorems/7f257a44-6bf0-5562-a793-c1ee8e864140
-- title:
--   Theorem 3 — Optimal Sample Complexity for List Learning (discrete data laws)
-- statement:
--   Let H⊆Yˣ be any hypothesis class with finite scale-ℓ DS dimension d, where ℓ≥1. There is a randomized ℓ-list learner A, chosen independently of the data distribution, such that for every H-realizable discrete probability distribution D on X×Y (all sets measurable, a countable set of probability one) and every 0<ε,δ<1,
--
--   $$m\ge\left\lceil\frac{512(d+\log(1/\delta))}{\varepsilon}\right\rceil
--   \quad\Longrightarrow\quad
--   \Pr_{S\sim D^m,r}\!\left[\operatorname{err}_D(A(S,r))>\varepsilon\right]\le\delta.$$
--
--   The constant is universal, independent of ℓ,X,Y,H and D. When d=0, the same conclusion holds for every m≥0 using the label-union rule. For d≥1 the learner is the explicitly defined randomized prefix-validation construction from one-inclusion predictors. Realizability means infimum error zero rather than an attained error-zero target. Every output list has size at most ℓ, and failure probability includes both sampling and internal randomness.
--
--   This is the companion upper learning theorem; it is not used to prove the published density goal.
--
--   Differences from the source:
--   - reading: 'any distribution D over X × Y' (no σ-algebra is fixed in the paper) → every discrete law: the σ-algebra of all subsets and a countable set of probability one (`IsDiscreteLaw`); reason: with an arbitrary σ-algebra and outer probabilities the statement is false (two point masses at one outcome with different σ-algebras give the same samples but need different predictions; counterexample of dbenbenn); for discrete laws every event is measurable, so no measurability assumption on the class or on the learner is needed; laws on uncountable spaces that are not countably supported are outside this statement
--   - encoding: probabilities over iid data and independent internal randomness, with realizability defined by an error infimum of zero → finite product sampling with an independent seed law and an ENNReal single-hypothesis infimum; reason: no attainment restriction is introduced; the empty-class infimum is infinity
--   - encoding: m = O((d + log(1/δ))/ε) → the sufficient budget ceil(512(d+log(1/δ))/ε), with zero samples allowed when d=0; reason: pp.19–20 give 4.82 and exp(−vε/12); the displayed n,R,v choices total at most 256(d+log(1/δ))/ε for d≥1, and dimension zero permits the label-union rule
--   - encoding: there exists a randomized list learner from one-inclusion predictors, sampled prefixes and validation → existential orientation choices in the explicit validatedLearner, with an independent uniform seed on [0,1) and conventional accuracy/confidence inputs; reason: the seed produces the same independent finite prefix choices; the rule is fixed before the data distribution, uses no target, and ignores surplus observations
-- source:
--   Chirag Pabbaraju, STOC 2027 submission #1246 (October 2026), p. 19, Theorem 3; proof pp. 19-20

import Definitions.hex_bf.hex_7b.Def_DSDensity1246_Main_dsModel
import Definitions.hex_b6.hex_be.Def_DSDensity1246_Main_Supplement_predictor
import Definitions.hex_3b.hex_1a.Def_DSDensity1246_Main_Supplement_discreteLaw

open MeasureTheory
open scoped ENNReal

set_option autoImplicit false

namespace DSDensity1246.Main.Supplement

/-- Theorem 3, pp.19–20: a distribution-independent randomized learner.
The explicit constant 512 follows from the proof's 4.82 and validation constants.
Accuracy and confidence range over their full open unit intervals; d=0 needs no data.
The orientation choices and the uniform seed law are conclusions, not assumptions.

The guarantee is stated for discrete data laws (`IsDiscreteLaw`: all sets measurable, a countable
set of probability one). For laws with an arbitrary σ-algebra and outer probabilities the
statement is false (counterexample of dbenbenn). -/
theorem optimal_realizable_list_learning_discrete {X Y : Type*}
    (H : Set (X → Y)) (ℓ d : ℕ) (hℓ : 1 ≤ ℓ) (hd : listDSDim ℓ H = d) :
    ∃ (C : OrientationChoice X Y ℓ H) (ρ : ProbabilityMeasure ℝ),
      (ρ : Measure ℝ) = volume.restrict (Set.Ico (0 : ℝ) 1) ∧
      ∀ (D : DataLaw (X × Y)), IsDiscreteLaw D → Realizable D H →
        ∀ ε δ : ℝ, 0 < ε → ε < 1 → 0 < δ → δ < 1 →
          ∀ m : ℕ,
            (if d = 0 then 0 else ⌈512 * ((d : ℝ) + Real.log (1 / δ)) / ε⌉₊) ≤ m →
            failureProbability D ρ (validatedLearner d C) ε δ m 0 ≤ ENNReal.ofReal δ := by sorry

end DSDensity1246.Main.Supplement
