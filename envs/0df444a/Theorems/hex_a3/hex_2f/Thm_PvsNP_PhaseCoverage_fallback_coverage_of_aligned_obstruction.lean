-- Prove2me | Theorems.hex_a3.hex_2f.Thm_PvsNP_PhaseCoverage_fallback_coverage_of_aligned_obstruction
-- name    : PvsNP.PhaseCoverage.fallback_coverage_of_aligned_obstruction
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T17:29:19.778221+00:00
-- url     : https://prove2.me/theorems/a32fca27-2dad-5205-8e19-b469f08020f0
-- title:
--   Fallback coverage from aligned-block obstructions
-- statement:
--   A Boolean scan partitions its consumed symbols into finitely many phases, each consisting of an interval where a fixed predictor matches the target and at most one additional endpoint. Suppose every designated fast predictor has a disagreement inside each aligned size-2^dim block contained in its matching interval. If there are at most phaseCap phases and the first freePrefix symbols of each remaining phase are uncharged, at least total minus phaseCap times max(2^(dim+1), freePrefix) consumed symbols remain charged.
-- source:
--   Aligned dyadic blocks and exact version-space phase scans.

import Mathlib

theorem PvsNP.PhaseCoverage.fallback_coverage_of_aligned_obstruction {Phase : Type*} [Fintype Phase] [DecidableEq Phase]
    (target : ℕ → Bool) (predict : Phase → ℕ → Bool) (fast : Finset Phase)
    (start matched endpoint : Phase → ℕ) (total dim phaseCap freePrefix : ℕ)
    (partition : total = ∑ phase, (matched phase + endpoint phase))
    (budget : Fintype.card Phase ≤ phaseCap)
    (endpointBound : ∀ phase, endpoint phase ≤ 1)
    (agreement : ∀ phase address, start phase ≤ address →
      address < start phase + matched phase → predict phase address = target address)
    (obstruction : ∀ phase ∈ fast, ∀ index : ℕ,
      start phase ≤ index * 2 ^ dim →
      index * 2 ^ dim + 2 ^ dim ≤ start phase + matched phase →
      ∃ offset < 2 ^ dim,
        predict phase (index * 2 ^ dim + offset) ≠ target (index * 2 ^ dim + offset)) :
    total - phaseCap * max (2 ^ (dim + 1)) freePrefix ≤
      ∑ phase, if phase ∈ fast then 0 else matched phase + endpoint phase - freePrefix := by sorry
