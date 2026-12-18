-- Prove2me | Theorems.hex_d5.hex_00.Thm_StationaryBipMatching_offline_dual_certificate
-- name    : StationaryBipMatching.offline_dual_certificate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T22:01:25.989826+00:00
-- url     : https://prove2.me/theorems/d5007239-5b5e-55e0-9c01-d501c8a10a73
-- title:
--   Optimal dual prices for offline arrival and subset capacities
-- statement:
--   There are feasible offline LP rates $x$ and nonnegative prices $a_i,b_{j,H}$ for the arrival and subset constraints. Each edge reward is covered,
--   $$r_{ij}\le a_i+\sum_{H\ni i}b_{j,H},$$
--   and the total price of the capacities equals the primal objective:
--   $$\sum_{ij}r_{ij}x_{ij}=\sum_i\lambda_i a_i+\sum_{j,H}\gamma_j(1-e^{-\sum_{i\in H}\lambda_i/\mu_i})b_{j,H}.$$
--
--   The same prices bound every individual feasible matching using its realized supplies and opportunities. This gives a measurable upper bound on the clairvoyant optimum before taking expectations.
-- source:
--   AmaniHamedani, Aouad, Pollner and Saberi, arXiv:2411.08218v1, https://arxiv.org/pdf/2411.08218v1, Appendix E.1, p. 43, objective and constraints (54)–(56) of (TLPoff), by finite LP strong duality. The source gives the primal LP; the displayed certificate is its dual.

import Definitions.hex_13.hex_cf.Def_StationaryBipMatching_LP

open StationaryBipMatching
open scoped Classical

theorem StationaryBipMatching.offline_dual_certificate {m k : ℕ} (M : Market m k) :
    ∃ (x : LPSol m k) (a : Fin m → ℝ) (b : Fin k → Finset (Fin m) → ℝ),
      M.offFeasible x ∧ (∀ i, 0 ≤ a i) ∧ (∀ j H, 0 ≤ b j H) ∧
      (∀ i j, M.reward i j ≤ a i + ∑ H : Finset (Fin m), if i ∈ H then b j H else 0) ∧
      M.lpGain x = (∑ i, M.offRate i * a i) +
        ∑ j, ∑ H : Finset (Fin m), (M.onRate j * (1 - Real.exp (-(∑ i ∈ H, M.offRate i / M.patience i)))) * b j H := by sorry
