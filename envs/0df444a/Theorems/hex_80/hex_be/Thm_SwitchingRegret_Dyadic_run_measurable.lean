-- Prove2me | Theorems.hex_80.hex_be.Thm_SwitchingRegret_Dyadic_run_measurable
-- name    : SwitchingRegret.Dyadic.run_measurable
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T18:05:03.165878+00:00
-- url     : https://prove2.me/theorems/80be37aa-f1bc-55a5-a9a2-a6e31d28de6d
-- title:
--   Measurability of the run-level statistics of Algorithm 1
-- statement:
--   For a fixed loss table $\ell$ and comparator $u$, the following functions of the run seed $\omega$ are measurable: the distributional regret $\sum_{t=1}^T(\langle p_t,\ell_t\rangle-\ell_{t,u_t})$; the epoch decomposition $\sum_j\mathrm{Reg}^q_{I_j}(u)-\sum_jC_j$; the stability-minus-credit quantity $\sum_j\eta_jK|I_j|-\sum_jC_j$; the number of epochs $N$; and, for each $j$, the start round $\tau_j$ of epoch $j$, the main-sequence regret on $I_j$, the length $|I_j|$ and the credit $C_j$.
-- source:
--   Mengxiao Zhang, Toward Optimal Switching Regret for Multi-Armed Bandits with Oblivious Adversary, STOC 2027 submission #99, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/99.pdf, Section 2 (regret) and Section 4, eq. (12) and Lemma 4.8

import Definitions.hex_16.hex_56.Def_SwitchingRegret_Dyadic_Continuation

open MeasureTheory

namespace SwitchingRegret.Dyadic

theorem run_measurable {K T : ℕ} [NeZero K] (ell : LossTable K) (u : ℕ → Fin K) :
    Measurable (fun omega : RunSeed T => regretOn (run ell omega) ell u (Finset.Icc 1 T) false) ∧
      Measurable (fun omega : RunSeed T => decomposition (run ell omega) ell u) ∧
      Measurable (fun omega : RunSeed T => stabilityMinusCredit (run ell omega) ell) ∧
      Measurable (fun omega : RunSeed T => numEpochs (run ell omega)) ∧
      (∀ j, Measurable fun omega : RunSeed T => epochStart (run ell omega) j) ∧
      (∀ j, Measurable fun omega : RunSeed T =>
        regretOn (run ell omega) ell u (epochRounds (run ell omega) j) true) ∧
      (∀ j, Measurable fun omega : RunSeed T => ((epochRounds (run ell omega) j).card : ℝ)) ∧
      (∀ j, Measurable fun omega : RunSeed T => epochCredit (run ell omega) ell j) := by sorry

end SwitchingRegret.Dyadic
