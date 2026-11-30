-- Prove2me | Theorems.hex_5d.hex_31.Thm_WangRenyiEntropy_Noninteger_prefix_reduction
-- name    : WangRenyiEntropy.Noninteger.prefix_reduction
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:46:03.70074+00:00
-- url     : https://prove2.me/theorems/5d31db79-9ec2-5e3d-99fc-aa27e7bd5011
-- title:
--   A fixed-size estimator runs on a Poissonized word, except when the word is too short
-- statement:
--   Every estimator in the multinomial model induces one in the Poissonized model.
--
--   Let $d,n$ be integers and $A$ a randomized estimator on words of length $n$ over $d$ symbols. There is a randomized estimator $A'$ on words of random length such that for every Poisson mean $M\ge0$, every law $p$, every target $h$ and every $\varepsilon$,
--   $$\Pr_{w\sim p^{\otimes n}}\big[|A(w)-h|\le\varepsilon\big]\le\Pr\big[|A'(W)-h|\le\varepsilon\big]+\Pr\big[\mathrm{Poi}(M)<n\big],$$
--   where $W$ is a word whose length is $\mathrm{Poi}(M)$ and whose letters are iid from $p$ given the length.
--
--   $A'$ applies $A$ to the first $n$ letters when the observed length is at least $n$; the first $n$ letters of such a word are iid from $p$. This is the direction of Fact 1.2 used for the lower bound.
-- source:
--   Qisheng Wang, Settling the Sample Complexity of Rényi Entropy Estimation, STOC 2027 submission #447, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/447.pdf, printed p. 3 (Fact 1.2; [AOST17, Lemma 17])

import Mathlib
import Definitions.hex_53.hex_56.Def_WangRenyiEntropy_Noninteger_Estimator

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WangRenyiEntropy.Noninteger

theorem prefix_reduction (d n : ℕ) (A : Estimator (Word d n)) :
    ∃ A' : Estimator (PoissonWord d), ∀ (M : ℝ) (p : Law d) (target ε : ℝ), 0 ≤ M →
      successProbability (multinomialLaw n p) A target ε ≤
        successProbability (poissonWordLaw M p) A' target ε +
          poissonMeasure (Real.toNNReal M) {k | k < n} := by sorry

end WangRenyiEntropy.Noninteger
