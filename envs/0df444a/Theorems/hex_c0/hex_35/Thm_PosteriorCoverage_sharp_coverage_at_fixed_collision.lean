-- Prove2me | Theorems.hex_c0.hex_35.Thm_PosteriorCoverage_sharp_coverage_at_fixed_collision
-- name    : PosteriorCoverage.sharp_coverage_at_fixed_collision
-- status  : Proved
-- author  : @hao jia
-- created : 2026-11-30T05:36:06.331277+00:00
-- url     : https://prove2.me/theorems/c03520c1-6206-502d-951c-332fc74a7e21
-- title:
--   Sharp finite-record coverage at a fixed mean posterior collision probability
-- statement:
--   For m=k+l labels with k,l positive, select k labels per record. At fixed mean posterior collision probability C between 1/m and 1, the greatest achievable average coverage is min(1,k/m+sqrt(k*l/m*(C−1/m))). The bound applies to arbitrary finite record probabilities and conditional mass distributions; it is attained for every feasible C. The sharp examples can have a uniform prior on the named labels.
-- source:
--   Formalized research result, inventory entry S01-03.

import Definitions.hex_45.hex_a4.Def_B66S0103
open PosteriorCoverage

theorem PosteriorCoverage.sharp_coverage_at_fixed_collision (k l : Nat) (hkN : 0<k) (hlN : 0<l) (C : ℝ) (lo : 1/((k:ℝ)+l)≤C) (hi : C≤1) : IsGreatest {a : ℝ | PosteriorCoverage.realizes k l C a} (PosteriorCoverage.envelope k l C) ∧ PosteriorCoverage.uniformPrior k l (Nat.add_pos_left hkN l) := by sorry
