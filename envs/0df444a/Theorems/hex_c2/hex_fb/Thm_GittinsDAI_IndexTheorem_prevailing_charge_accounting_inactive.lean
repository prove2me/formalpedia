-- Prove2me | Theorems.hex_c2.hex_fb.Thm_GittinsDAI_IndexTheorem_prevailing_charge_accounting_inactive
-- name    : GittinsDAI.IndexTheorem.prevailing_charge_accounting_inactive
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T15:06:12.672083+00:00
-- url     : https://prove2.me/theorems/c2fb34ca-9f8d-5b6d-8afd-aeefa8628af1
-- title:
--   Exact prevailing-charge accounting with the idle-arm retirement loss
-- statement:
--   This is the exact form of the prevailing-charge accounting identity in Weber's proof of the Gittins index theorem, with the loss incurred by arms that are left idle in the middle of an excursion made explicit.
--
--   Consider the discounted $k$-armed Markov bandit with common kernel $P$, reward $r$ and discount $\alpha\in(0,1)$, satisfying the integrability assumption $E_x\sum_t\alpha^t|r(X_t)|<\infty$, and let $\pi$ be any (randomized, history-dependent) policy started from the state vector $x$. Write $\nu$ for the Gittins index, $y_i(n)$ for the state of arm $i$ after $n$ rounds, $A_n$ for the arm played in round $n$, and
--   $$\lambda_i(n)=\min_{s\le n}\nu(y_i(s))$$
--   for the prevailing charge of arm $i$ (the least index exposed so far). For a charge $\gamma$ let $G(\gamma,y)=\max\bigl(0,\sup_{\tau\ge1}E_y\sum_{t<\tau}\alpha^t(r(X_t)-\gamma)\bigr)$ be the value of the retirement game, and let $\Phi_n=\sum_i G(\lambda_i(n),y_i(n))$ be the retirement potential after $n$ rounds. Then for every horizon $N$,
--   $$\sum_{n<N}\alpha^n E^\pi[r(y_{A_n}(n))]+\alpha^N E^\pi[\Phi_N]+(1-\alpha)\sum_{n<N}\alpha^n E^\pi\Bigl[\sum_{i\ne A_n}G(\lambda_i(n),y_i(n))\Bigr]=\sum_{n<N}\alpha^n E^\pi[\lambda_{A_n}(n)],$$
--   and each of the inactive-loss integrands $\sum_{i\ne A_n}G(\lambda_i(n),y_i(n))$ is integrable.
--
--   The right-hand side is the finite discounted prevailing-charge value of $\pi$. Since $G\ge0$, the identity strengthens the inequality "reward $\le$ prevailing charges": the deficit is exactly the terminal potential plus the discounted retirement values of the idle arms, and the latter vanishes only if every idle arm has index at most its prevailing charge. This is the first of the two strict comparisons needed for the "only if" half of the DAI Theorem.
--
--   **Formalization Note** The expectations in round $n$ are taken under `(markovBanditMeasure P π x n).compProd (markovBanditStepKernel P π n)`, whose points are (history, (selected arm, next state)); $G$ is `gittinsRetirementValue` and $\lambda$ is `currentHistoryPrevailingCharge`.
-- source:
--   Lattimore & Szepesvári, Bandit Algorithms (CUP 2020), proof of Theorem 35.9, pp. 450-453 (prevailing-charge accounting, Lemma 35.10 interleaving); Weber (1992), On the Gittins index for multiarmed bandits, Ann. Appl. Probab. 2(4), 1024-1033, Section 2; used for the 'only if' half of the DAI Theorem, Gittins (1979), J. R. Statist. Soc. B 41(2), Section 3, p. 154

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Definitions.hex_96.hex_e4.Def_GittinsPrevailingChargeValue

open MeasureTheory ProbabilityTheory BanditAlgorithm

namespace GittinsDAI.IndexTheorem

theorem prevailing_charge_accounting_inactive {k : ℕ} {S : Type*} [MeasurableSpace S]
    [StandardBorelSpace S] (P : Kernel S S) [IsMarkovKernel P]
    {r : S → ℝ} (hr : Measurable r) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hint : DiscountedRewardIntegrable P r α)
    (π : MarkovBanditPolicy k S) (x : Fin k → S) (N : ℕ) :
    (∀ n : ℕ, Integrable (fun p : MarkovBanditHistory k S n × (Fin k × S) ↦
        ∑ i ∈ Finset.univ.erase p.2.1,
          gittinsRetirementValue P r α
            (currentHistoryPrevailingCharge (gittinsIndex P r α) n p.1 i) (p.1.2 i))
      ((markovBanditMeasure P π x n).compProd (markovBanditStepKernel P π n))) ∧
    (∑ n ∈ Finset.range N, α ^ n * markovBanditRoundReward P r π x n) +
        α ^ N * markovBanditExpectedRetirementPotential P r α π x N +
        (1 - α) * ∑ n ∈ Finset.range N, α ^ n *
          ∫ p, (∑ i ∈ Finset.univ.erase p.2.1,
            gittinsRetirementValue P r α
              (currentHistoryPrevailingCharge (gittinsIndex P r α) n p.1 i) (p.1.2 i))
            ∂(markovBanditMeasure P π x n).compProd (markovBanditStepKernel P π n) =
      markovBanditFinitePrevailingChargeValue P r α π x N := by
  sorry

end GittinsDAI.IndexTheorem
