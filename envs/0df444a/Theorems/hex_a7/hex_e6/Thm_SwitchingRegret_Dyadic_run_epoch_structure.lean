-- Prove2me | Theorems.hex_a7.hex_e6.Thm_SwitchingRegret_Dyadic_run_epoch_structure
-- name    : SwitchingRegret.Dyadic.run_epoch_structure
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:04:59.116629+00:00
-- url     : https://prove2.me/theorems/a7e68a7e-68b4-4748-9279-c1f80eb2c3f3
-- title:
--   Epoch structure of a run of Algorithm 1
-- statement:
--   Let $2\le K<T$ and $\ell\in[0,1]^{T\times K}$. For every run seed, let $N$ be the epoch label at round $T$. Then
--
--   1. $1\le N\le T$;
--   2. every round $t\in\{1,\ldots,T\}$ carries an epoch label in $\{1,\ldots,N\}$;
--   3. every epoch $j\in\{1,\ldots,N\}$ is reached, i.e. its first round is at most $T$;
--   4. every label outside $\{1,\ldots,N\}$ has no rounds;
--   5. every completed epoch $j<N$ has credit $C_j\ge 4KT\eta_j$.
-- source:
--   Mengxiao Zhang, Toward Optimal Switching Regret for Multi-Armed Bandits with Oblivious Adversary, STOC 2027 submission #99, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/99.pdf, Algorithm 1 (restart rule, line 24) and Section 4, Steps 1 and 3

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic

theorem run_epoch_structure {K T : ℕ} [NeZero K] (hK : 2 ≤ K) (hT : K < T)
    (ell : LossTable K) (hell : validLoss T ell) (omega : RunSeed T) :
    let R := run ell omega
    1 ≤ numEpochs R ∧ numEpochs R ≤ T ∧
      (∀ t ∈ Finset.Icc 1 T, (R t).state.epoch ∈ Finset.Icc 1 (numEpochs R)) ∧
      (∀ j ∈ Finset.Icc 1 (numEpochs R), epochStart R j ≤ T) ∧
      (∀ j, j ∉ Finset.Icc 1 (numEpochs R) → epochRounds R j = ∅) ∧
      (∀ j ∈ Finset.Icc 1 (numEpochs R), j < numEpochs R →
        4 * (K : ℝ) * T * eta K T j ≤ epochCredit R ell j) := by sorry

end SwitchingRegret.Dyadic
