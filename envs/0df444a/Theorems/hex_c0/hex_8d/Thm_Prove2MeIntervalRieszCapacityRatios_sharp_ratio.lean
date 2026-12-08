-- Prove2me | Theorems.hex_c0.hex_8d.Thm_Prove2MeIntervalRieszCapacityRatios_sharp_ratio
-- name    : Prove2MeIntervalRieszCapacityRatios.sharp_ratio
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:35:36.309713+00:00
-- url     : https://prove2.me/theorems/c08d4dee-ad37-53d7-a30b-167eb738bf37
-- title:
--   The full one-dimensional range and both equality cases
-- statement:
--   For −1<r<s<1, let K be compact with Cₛ(K)>0. Then Cᵣ(K)/Cₛ(K) is at most Cᵣ([0,1])/Cₛ([0,1]). If s>0, equality holds exactly for nondegenerate closed intervals. If s≤0, equality holds exactly when K contains a nondegenerate interval whose complement within K has zero inner Cₛ-capacity. [Original source](https://arxiv.org/html/2609.11186v1#S4.SS1) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/fan-interval-riesz-capacity/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/fan-interval-riesz-capacity/AUDIT.md)
-- source:
--   Fan, Riesz capacity ratios with negative exponents, Conjecture 4.1, and Clark–Laugesen Conjecture 12, https://arxiv.org/html/2609.11186v1#S4.SS1

import Definitions.hex_b6.hex_d9.Def_Prove2MeIntervalRieszCapacityRatios

open Prove2MeIntervalRieszCapacityRatios

open scoped BigOperators

theorem Prove2MeIntervalRieszCapacityRatios.sharp_ratio (K : Set ℝ) (hK : IsCompact K) (r s : ℝ)
    (hr : -1 < r) (hrs : r < s) (hs : s < 1) (hcap : 0 < capacity s K) :
    capacity r K / capacity s K ≤ unitRatio r s ∧
    (capacity r K / capacity s K = unitRatio r s ↔
      if 0 < s then ∃ a b : ℝ, a < b ∧ K = Set.Icc a b
      else ∃ a b : ℝ, a < b ∧ Set.Icc a b ⊆ K ∧
        innerCapacity s (K \ Set.Icc a b) = 0) := by sorry
