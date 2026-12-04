-- Prove2me | Theorems.hex_ab.hex_ec.Thm_DSDensity1246_Main_Supplement_optimal_realizable_list_learning_measurable
-- name    : DSDensity1246.Main.Supplement.optimal_realizable_list_learning_measurable
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-04T15:21:48.064049+00:00
-- url     : https://prove2.me/theorems/abecb484-dba9-5b06-b9fe-9cb25c8ff230
-- title:
--   Theorem 3 — Optimal Sample Complexity for List Learning (laws for which the one-inclusion predictors are measurable)
-- statement:
--   Let $H\subseteq\mathcal Y^{\mathcal X}$ be any hypothesis class with finite scale-$\ell$ DS dimension $d$, where $\ell\ge1$. Let $C$ choose, for every unlabeled sequence $S\in\mathcal X^n$, an $\ell$-list orientation of the one-inclusion graph of $H|_S$ whose outdegrees are at most $\lceil\text{maximum density}\rceil$ (such orientations exist by Lemma A.1), and let $A$ be the randomized $\ell$-list learner of pp. 19–20 built from $C$: one-inclusion predictors on random prefixes of the training sample followed by holdout validation, with a uniform seed on $[0,1)$.
--
--   Let $D$ be an $H$-realizable probability distribution on $\mathcal X\times\mathcal Y$, with any $\sigma$-algebra for which the one-inclusion predictors of $C$ are measurable (for every $n$ the event $\{(S,(x,y)) : y\notin\mu_{C,S}(x)\}$ is measurable in $(\mathcal X\times\mathcal Y)^n\times(\mathcal X\times\mathcal Y)$). Then for every $0<\varepsilon,\delta<1$,
--
--   $$
--   m\ge\left\lceil\frac{512\,(d+\log(1/\delta))}{\varepsilon}\right\rceil
--   \quad\Longrightarrow\quad
--   \Pr_{S\sim D^m,\,r}\!\left[\operatorname{err}_D(A(S,r))>\varepsilon\right]\le\delta .
--   $$
--
--   When $d=0$ the same conclusion holds for every $m\ge0$ with the label-union rule. The constant is universal. Realizability means infimum error zero, not an attained error-zero target. Every output list has size at most $\ell$, and the failure probability is over both the sample and the internal randomness.
--
--   This is the companion upper bound (Theorem 3 of the paper) in the form suggested by dbenbenn after his counterexample to the first formal statement: the data law is restricted to those for which the error sets are measurable. It complements the version for discrete laws; neither is used to prove the density goal.
--
--   Differences from the source:
--   - reading: 'any distribution D over X × Y' (no σ-algebra is fixed in the paper) → every law, with any σ-algebra, for which the one-inclusion predictors of the orientation choice are jointly measurable (`PredictorsMeasurable`); reason: with an arbitrary σ-algebra and outer probabilities the unrestricted statement is false (counterexample of dbenbenn), and a condition on the law alone (such as standard Borel) does not make the error events measurable, because hypotheses and orientations are arbitrary
--   - encoding: 'there exists a learner' → the guarantee for the explicit validated learner built from every orientation choice with the outdegree bound of Lemma A.1, and for the uniform seed on [0,1); reason: this lets the orientation be chosen measurably where the application allows it; existence of such orientation choices is Lemma A.1
--   - encoding: probabilities over iid data and independent internal randomness, with realizability defined by an error infimum of zero → finite product sampling with an independent seed law and an ENNReal single-hypothesis infimum; failure probability is an outer probability; reason: no attainment restriction is introduced
--   - encoding: m = O((d + log(1/δ))/ε) → the sufficient budget ceil(512(d+log(1/δ))/ε), with zero samples allowed when d=0; reason: pp.19–20 give 4.82 and exp(−vε/12); the displayed n,R,v choices total at most 256(d+log(1/δ))/ε for d≥1
-- source:
--   Chirag Pabbaraju, STOC 2027 submission #1246 (October 2026), p. 19, Theorem 3; proof pp. 19-20

import Definitions.hex_bf.hex_7b.Def_DSDensity1246_Main_dsModel
import Definitions.hex_91.hex_2c.Def_DSDensity1246_Main_maximumDensity
import Definitions.hex_49.hex_62.Def_DSDensity1246_Main_Supplement_measurablePredictors
open MeasureTheory
open scoped ENNReal
set_option autoImplicit false

namespace DSDensity1246.Main.Supplement

/-- Theorem 3, pp.19–20, under a measurability hypothesis (repair suggested by dbenbenn).
`C` is any orientation choice with the small outdegree of Lemma A.1 on every one-inclusion graph,
the seed is uniform on `[0,1)`, and the data law `D` may carry any σ-algebra for which the
one-inclusion predictors of `C` are measurable (`PredictorsMeasurable`). Then the validated
learner of pp.19–20 has failure probability at most `δ` from
`⌈512 (d + log(1/δ)) / ε⌉` examples (no examples if `d = 0`). -/
theorem optimal_realizable_list_learning_measurable {X Y : Type*}
    (H : Set (X → Y)) (ℓ d : ℕ) (hℓ : 1 ≤ ℓ) (hd : listDSDim ℓ H = d)
    (C : OrientationChoice X Y ℓ H)
    (hC : ∀ (n : ℕ) (S : Fin n → X) (w : MulticlassDS.Compress.proj H S),
      listOutdegree (C n S) w ≤ ⌈maximumDensity ℓ (MulticlassDS.Compress.proj H S) n⌉₊)
    (ρ : ProbabilityMeasure ℝ) (hρ : (ρ : Measure ℝ) = volume.restrict (Set.Ico (0 : ℝ) 1))
    (D : DataLaw (X × Y)) (hmeas : PredictorsMeasurable D C) (hreal : Realizable D H)
    (ε δ : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (m : ℕ) (hm : (if d = 0 then 0 else ⌈512 * ((d : ℝ) + Real.log (1 / δ)) / ε⌉₊) ≤ m) :
    failureProbability D ρ (validatedLearner d C) ε δ m 0 ≤ ENNReal.ofReal δ := by sorry

end DSDensity1246.Main.Supplement
