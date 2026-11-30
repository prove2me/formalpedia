-- Prove2me | Theorems.hex_8e.hex_bd.Thm_GittinsDAI_IndexTheorem_prevailing_charge_interleaving_gap
-- name    : GittinsDAI.IndexTheorem.prevailing_charge_interleaving_gap
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:06:08.782619+00:00
-- url     : https://prove2.me/theorems/8ebdcbe4-d550-5d42-8e42-3e1c4780d321
-- title:
--   Strict interleaving gap for prevailing charges
-- statement:
--   This is a strict form of the interleaving inequality (Lattimore–Szepesvári Lemma 35.10) in the proof of the Gittins index theorem: a policy that, in some round, plays an arm whose prevailing charge is below that of another arm pays a definite price in discounted prevailing charges.
--
--   Consider the discounted $k$-armed Markov bandit with common kernel $P$, reward $r$ and discount $\alpha\in(0,1)$ under the integrability assumption, and let $\lambda_i(n)=\min_{s\le n}\nu(y_i(s))$ be the prevailing charge of arm $i$ after $n$ rounds ($\nu$ the Gittins index). Let $\pi$ be any policy, $\pi^*$ a Gittins index policy, $x$ the initial state vector, $m<N$ and $i$ an arm. Then the random variable $\bigl(\lambda_i(m)-\lambda_{A_m}(m)\bigr)^+$ is integrable under the law of the first $m$ rounds of $\pi$ (together with the round-$m$ choice), and
--   $$\sum_{n<N}\alpha^nE^\pi[\lambda_{A_n}(n)]+\alpha^m(1-\alpha)\,E^\pi\bigl[(\lambda_i(m)-\lambda_{A_m}(m))^+\bigr]\le\sum_{n<N}\alpha^nE^{\pi^*}[\lambda_{A_n}(n)].$$
--
--   In words: in a round where $\pi$ plays an arm whose prevailing charge falls short of another arm's by $\delta>0$, $\pi$ loses at least $\alpha^m(1-\alpha)\delta$ in discounted prevailing charges relative to an index policy. Together with the exact accounting identity, this is the second comparison needed for the "only if" half of the DAI Theorem: an optimal policy almost surely plays an arm of maximal prevailing charge in every round.
--
--   **Formalization Note** $\lambda$ is `currentHistoryPrevailingCharge (gittinsIndex P r α)`; the round-$m$ expectation is taken under `(markovBanditMeasure P π x m).compProd (markovBanditStepKernel P π m)`, and $(\cdot)^+$ is written `max 0 (·)`.
-- source:
--   Lattimore & Szepesvári, Bandit Algorithms (CUP 2020), proof of Theorem 35.9, pp. 450-453 (prevailing-charge accounting, Lemma 35.10 interleaving); Weber (1992), On the Gittins index for multiarmed bandits, Ann. Appl. Probab. 2(4), 1024-1033, Section 2; used for the 'only if' half of the DAI Theorem, Gittins (1979), J. R. Statist. Soc. B 41(2), Section 3, p. 154

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Definitions.hex_96.hex_e4.Def_GittinsPrevailingChargeValue

open MeasureTheory ProbabilityTheory BanditAlgorithm

namespace GittinsDAI.IndexTheorem

theorem prevailing_charge_interleaving_gap {k : ℕ} {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hint : DiscountedRewardIntegrable P r α)
    (π πstar : MarkovBanditPolicy k S) (hπstar : IsGittinsIndexPolicy P r α πstar)
    (x : Fin k → S) {m N : ℕ} (hmN : m < N) (i : Fin k) :
    Integrable (fun p : MarkovBanditHistory k S m × (Fin k × S) ↦
        max 0 (currentHistoryPrevailingCharge (gittinsIndex P r α) m p.1 i -
          currentHistoryPrevailingCharge (gittinsIndex P r α) m p.1 p.2.1))
      ((markovBanditMeasure P π x m).compProd (markovBanditStepKernel P π m)) ∧
    markovBanditFinitePrevailingChargeValue P r α π x N +
        α ^ m * (1 - α) *
          ∫ p, max 0 (currentHistoryPrevailingCharge (gittinsIndex P r α) m p.1 i -
            currentHistoryPrevailingCharge (gittinsIndex P r α) m p.1 p.2.1)
            ∂(markovBanditMeasure P π x m).compProd (markovBanditStepKernel P π m) ≤
      markovBanditFinitePrevailingChargeValue P r α πstar x N := by
  sorry

end GittinsDAI.IndexTheorem
