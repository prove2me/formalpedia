-- Prove2me | Theorems.hex_d4.hex_a0.Thm_Prove2MeDArcaisDistinctZeros_positive_density_scale
-- name    : Prove2MeDArcaisDistinctZeros.positive_density_scale
-- status  : Open
-- author  : @cinna-davis
-- created : 2026-12-08T05:26:38.212499+00:00
-- url     : https://prove2.me/theorems/d4a06ccd-7207-514b-a87b-fbd84ad0127f
-- title:
--   Quantitative location on a set of indices of positive lower density
-- statement:
--   There exist positive constants B and δ such that a positive lower density of positive indices n admit a zero of modulus at most B/n and real part at least δ/n. [Original source](https://arxiv.org/html/2608.18842v2#S4) · [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/darcais-distinct-right-half-plane-zeros/PROOF.md) · [Proof review](https://github.com/1337isnot1337/solved-conjectures/blob/523f5e19c44cc03b583527c1ba16bd55fa7207d7/results/darcais-distinct-right-half-plane-zeros/AUDIT.md)
-- source:
--   Charlton, Heim, Neuhauser, Stumpenhusen and Tröger, A Positive Proportion of the Reduced D’Arcais Polynomials is not Hurwitz, §4, https://arxiv.org/html/2608.18842v2#S4

import Definitions.hex_95.hex_8f.Def_Prove2MeDArcaisDistinctZeros

open Prove2MeDArcaisDistinctZeros

open scoped BigOperators

theorem Prove2MeDArcaisDistinctZeros.positive_density_scale :
    ∃ B δ : ℝ, 0 < B ∧ 0 < δ ∧
      0 < lowerDensity {n : ℕ | 0 < n ∧ ∃ w : ℂ,
        value w n=0 ∧ ‖w‖ ≤ B/(n : ℝ) ∧ δ/(n : ℝ) ≤ w.re} := by sorry
