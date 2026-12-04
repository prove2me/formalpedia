-- Prove2me | Theorems.hex_c1.hex_4e.Thm_BayesOptStop_Scheme_alg2_implementation_correl
-- name    : BayesOptStop.Scheme.alg2_implementation_correl
-- status  : Open
-- author  : @dbenbenn
-- created : 2026-12-03T10:32:05.864146+00:00
-- url     : https://prove2.me/theorems/c14ef31b-4546-5ff6-a179-f683e40ab53d
-- title:
--   Implementing Algorithm 2 in the CORREL model (the machine part of Theorem 3)
-- statement:
--   There is a universal constant $C>0$ such that for every $\varepsilon\in(0,1]$ there is an admissible real-RAM program $P$ with the following property, in the CORREL model: arbitrary correlation given the hidden world, reached only through admissible probability and value oracles; input memory holds $K,m,n$, $\varepsilon$ and the reward values. For every valid instance satisfying the standing assumption, and for $J$ the least index with $\alpha_J \ge 1-\varepsilon/2$, where $\alpha_0 = 1/n$ and $\alpha_{j+1} = 1/(1+\ln(1/\alpha_j))$:
--
--   1. there are an online policy $A$ that is $\alpha_0$-competitive against the offline maximum, and estimators $E_\ell$ of $Z^{(\ell)}$ ($\ell \ge 0$), each with accuracy $\varepsilon/4$ and failure probability $\varepsilon/(4n)$, such that the expected reward of $P$ is at least the expected reward $r(A_J)$ of level $J$ of Algorithm 2 started from $A$ with these estimators;
--   2. on every path and every tape, $P$ halts within $C\,\big(K m\, 2^{J^2} (n/(\alpha_0\varepsilon))^{J+1}\big)^{C}$ steps.
--
--   This is what the proof of Theorem 3 (Section 3.4.1) needs from the algorithmic side: the baseline algorithm of the model (the paper's route: accepting the observation at a uniformly random time is $1/n$-competitive), the estimator of Lemma 4 and a program running Algorithm 2. The time bound is in the polynomial form $\mathrm{poly}(2^{j^2}(\cdot)^{j+1})$ of Lemma 4 rather than its explicit form, with $K$ and $m$ only to a fixed power. It contains no analysis of Algorithm 2: together with Lemma 5 (`BayesOptStop.Scheme.lemma_5`) and Lemma 6 (`BayesOptStop.Scheme.lemma_6`) it implies Theorem 3 (`BayesOptStop.Scheme.theorem_3`). It is a decomposition step introduced by solvers, not a numbered statement of the paper.
--
--   **Formalization Note** The statement asks only for an inequality between expected rewards; $A$ and the estimators are existentially quantified and need not be given to the program.
-- source:
--   Bayesian Optimal Stopping: Invincible Prophets and Achievable Philosophers, STOC 2027 submission 287 (https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/287.pdf), pp. 10, 12, 15, 21, Proof of Theorem 3 (Section 3.4.1), implementation of Algorithm 2 in the CORREL model.

import Definitions.hex_62.hex_08.Def_BayesOptStop_Scheme_Algorithms
import Definitions.hex_c8.hex_16.Def_BayesOptStop_Scheme_Machine

open MeasureTheory

namespace BayesOptStop.Scheme

theorem alg2_implementation_correl :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      ∃ P : Program, Admissible P ∧
        ∀ (K m n : ℕ), 0 < K → 0 < m → 0 < n →
        ∀ I : Instance K m n, I.Valid → I.Standing →
        ∀ o : Oracle, I.OracleAdmissible o →
        ∀ J : ℕ, IsLeast {j : ℕ | 1 - ε / 2 ≤ alphaSeq (1 / (n : ℝ)) j} J →
          (∃ A : Policy m n, I.PolicyValid A ∧ I.Competitive A (1 / (n : ℝ)) I.pathMax ∧
            ∃ E : ℕ → Estimator m n,
              (∀ ℓ, I.EstimatorGuarantee (E ℓ) (I.Zseq (1 / (n : ℝ)) ℓ) (ε / 4)) ∧
              I.reward (I.alg2 A (1 / (n : ℝ)) E J) ≤ I.programReward P o (I.correlInput ε)) ∧
          ∀ (ω : Fin n → Fin m) (u : ℕ → ℝ), TapeInSupport u →
            HaltsWithin P (I.obsList ω) o (I.correlInput ε) u
              (C * ((K : ℝ) * m * (2 : ℝ) ^ (J ^ 2) * ((n : ℝ) / ((1 / (n : ℝ)) * ε)) ^ (J + 1)) ^ C) := by sorry

end BayesOptStop.Scheme
