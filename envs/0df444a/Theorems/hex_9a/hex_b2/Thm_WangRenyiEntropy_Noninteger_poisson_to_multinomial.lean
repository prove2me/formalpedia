-- Prove2me | Theorems.hex_9a.hex_b2.Thm_WangRenyiEntropy_Noninteger_poisson_to_multinomial
-- name    : WangRenyiEntropy.Noninteger.poisson_to_multinomial
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:45:10.470056+00:00
-- url     : https://prove2.me/theorems/9ab29e23-be81-4b68-8f86-0c2e58ffd9a8
-- title:
--   Simulating two independent Poissonized batches inside a fixed multinomial sample
-- statement:
--   A two-batch Poissonized statistic can be run on a fixed-size iid sample, at the cost of a Poisson tail.
--
--   Let $d,N\ge0$ be integers, $n\ge0$ real, and $f:\mathbb N^d\times\mathbb N^d\to\mathbb R$ any function of two count vectors. There is a randomized estimator $A$ on words of length $N$ over $d$ symbols, independent of the unknown law, such that for every law $p$, every target $h$ and every $\varepsilon$,
--   $$\Pr\big[|f(X,Y)-h|\le\varepsilon\big]\le \Pr_{w\sim p^{\otimes N}}\big[|A(w)-h|\le\varepsilon\big]+\Pr\big[\mathrm{Poi}(2n)>N\big],$$
--   where on the left $X_i,Y_i\sim\mathrm{Poi}(np_i)$ are all independent, and the probability on the right includes the internal randomness of $A$.
--
--   The estimator draws independent $a,b\sim\mathrm{Poi}(n)$; if $a+b\le N$ it applies $f$ to the symbol counts of the first $a$ observations and of the next $b$ observations. Counts of a Poisson number of iid draws are independent Poisson variables, so this reproduces the two-batch experiment except on the event $a+b>N$. This is the direction of Fact 1.2 used for the upper bound.
-- source:
--   Qisheng Wang, Settling the Sample Complexity of Rényi Entropy Estimation, STOC 2027 submission #447, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/447.pdf, printed p. 3 (Fact 1.2; [AOST17, Lemma 7], [JVHW15, Lemma 16])

import Mathlib
import Definitions.hex_53.hex_56.Def_WangRenyiEntropy_Noninteger_Estimator

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WangRenyiEntropy.Noninteger

theorem poisson_to_multinomial (d : ℕ) (n : ℝ) (hn : 0 ≤ n) (N : ℕ)
    (f : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) :
    ∃ A : Estimator (Word d N), ∀ (p : Law d) (target ε : ℝ),
      (twoBatchLaw n p) {xy | |f xy - target| ≤ ε} ≤
        successProbability (multinomialLaw N p) A target ε +
          poissonMeasure (Real.toNNReal (2 * n)) {k | N < k} := by sorry

end WangRenyiEntropy.Noninteger
