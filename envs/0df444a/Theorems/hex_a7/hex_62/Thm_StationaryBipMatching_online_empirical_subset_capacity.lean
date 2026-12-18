-- Prove2me | Theorems.hex_a7.hex_62.Thm_StationaryBipMatching_online_empirical_subset_capacity
-- name    : StationaryBipMatching.online_empirical_subset_capacity
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T21:49:02.558995+00:00
-- url     : https://prove2.me/theorems/a762b692-1957-58e2-bc60-2a5863b0e69e
-- title:
--   Subset availability bounds the finite-horizon online match flow
-- statement:
--   Let $H$ be any subset of offline types, $j$ an online type, and $T>0$. The expected number of type-$j$ arrivals matched to $H$, per unit time, satisfies
--   $$\frac{1}{T}\sum_{i\in H}\mathbb E[M_{ij}(T)]\le\gamma_j\left(1-e^{-\sum_{i\in H}\lambda_i/\mu_i}\right).$$
--
--   Only arrivals that find a live node of a type in $H$ can contribute. The stationary availability bound also bounds availability when the system starts empty.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Appendix C.1, pp. 29–30, equation (32) and subset inequality immediately following it.

import Definitions.hex_13.hex_cf.Def_StationaryBipMatching_LP
import Definitions.hex_4a.hex_c5.Def_DynStochMatching_Reward_Counts

open StationaryBipMatching DynStochMatching.Reward MeasureTheory
open scoped ENNReal

theorem StationaryBipMatching.online_empirical_subset_capacity {m k : ℕ} (M : Market m k) (π : MatchingPolicy)
    (hπ : admissible M.toInstance π) (T : ℝ) (hT : 0<T) (j : Fin k) (H : Finset (Fin m)) :
    (∑ i ∈ H, expectedMatchCount M.toInstance π (Fin.castAdd k i) (Fin.natAdd m j) T / T) ≤
      M.onRate j * (1 - Real.exp (-(∑ i ∈ H, M.offRate i / M.patience i))) := by sorry
