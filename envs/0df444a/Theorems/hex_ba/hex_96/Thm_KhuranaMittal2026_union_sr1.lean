-- Prove2me | Theorems.hex_ba.hex_96.Thm_KhuranaMittal2026_union_sr1
-- name    : KhuranaMittal2026.union_sr1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T00:03:00.270968+00:00
-- url     : https://prove2.me/theorems/ba96ac03-26e5-5862-9fa2-556e06cc17d1
-- title:
--   Construction 2.2: if every unimodular row of R_i is reducible in R_{i+1}, the union of the chain has stable range one
-- statement:
--   For an increasing chain of subrings R_0 ⊆ R_1 ⊆ ... of a commutative ring such that each unimodular row (a, b) of R_i has a + bc invertible in R_{i+1} for some c in R_{i+1}, the union has stable range one.
-- source:
--   D. Khurana and S. Mittal, Unit-central rings with stable range one, arXiv:2612.21484 (2026), Construction 2.2

import Definitions.hex_45.hex_6b.Def_KhuranaMittal2026_Defs
import Mathlib

namespace KhuranaMittal2026

theorem union_sr1 {A : Type*} [CommRing A] (R : ℕ → Subring A) (hmono : Monotone R)
    (hred : ∀ i, ∀ a ∈ R i, ∀ b ∈ R i, (∃ r ∈ R i, ∃ s ∈ R i, a * r + b * s = 1) →
      ∃ c ∈ R (i + 1), ∃ v ∈ R (i + 1), (a + b * c) * v = 1) :
    StableRangeOne ↥(⨆ i, R i) := by
  sorry

end KhuranaMittal2026
