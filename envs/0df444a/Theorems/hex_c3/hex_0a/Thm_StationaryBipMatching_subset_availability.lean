-- Prove2me | Theorems.hex_c3.hex_0a.Thm_StationaryBipMatching_subset_availability
-- name    : StationaryBipMatching.subset_availability
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:57:36.482308+00:00
-- url     : https://prove2.me/theorems/c30aab0b-97ab-5334-a348-2aa8f6301c06
-- title:
--   Subset availability from an empty initial market
-- statement:
--   For any subset $H$ of offline types, at any time $t\ge0$ starting from an empty market, the probability of having an earlier arrival from $H$ whose patience deadline is at least $t$ satisfies
--   $$\Pr(\exists i\in H:\ A_i(t)>0)\le 1-\exp\!\left(-\sum_{i\in H}\lambda_i/\mu_i\right).$$
--
--   Here $A_i$ counts all surviving nodes, including those already matched. The bound is the stationary availability probability in equation (32).
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Appendix C.1, pp. 29–30, equation (32) and the finite-time empty-start comparison for the same immigration–death queues.

import Definitions.hex_13.hex_cf.Def_StationaryBipMatching_LP

open MeasureTheory DynStochMatching.Reward StationaryBipMatching
open scoped ENNReal Classical

theorem StationaryBipMatching.subset_availability {m k : ℕ} (M : Market m k) (hn : 0 < m+k) (H : Finset (Fin m)) {t : ℝ} (ht : 0 ≤ t) :
    seedLaw {ω | ∃ (a : ℕ) (i : Fin m), i ∈ H ∧
        arrivalType M.toInstance.toMarkedPoissonData ω a = some (Fin.castAdd k i) ∧
        arrivalTime M.toInstance.toMarkedPoissonData ω a < t ∧ t ≤ departureTime M.toInstance ω a} ≤
      ENNReal.ofReal (1 - Real.exp (-(∑ i ∈ H, M.offRate i / M.patience i))) := by sorry
