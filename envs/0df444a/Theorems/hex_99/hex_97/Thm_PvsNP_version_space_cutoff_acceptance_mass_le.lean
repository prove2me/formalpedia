-- Prove2me | Theorems.hex_99.hex_97.Thm_PvsNP_version_space_cutoff_acceptance_mass_le
-- name    : PvsNP.version_space_cutoff_acceptance_mass_le
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-28T00:49:46.542384+00:00
-- url     : https://prove2.me/theorems/999724e2-0768-5959-9ea0-221125496a4d
-- title:
--   A data-dependent acceptance time is covered by fixed candidate cutoffs
-- statement:
--   In a finite weighted seed space, suppose each acceptance has a witness that fits at the time of acceptance, and that time is at or after the witness cutoff. If fitting is preserved when moving earlier, the total acceptance weight is at most the sum, over all witnesses, of the weight of seeds on which that witness fits at its own cutoff.
-- source:
--   One-sided soundness for size-dependent stopping in a sampled version space.

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat

set_option autoImplicit false

theorem PvsNP.version_space_cutoff_acceptance_mass_le {Seed Candidate : Type}
    [DecidableEq Seed] [DecidableEq Candidate]
    (seeds accepted : Finset Seed) (candidates : Finset Candidate)
    (weight : Seed → ℚ) (nonnegative : ∀ seed ∈ seeds, 0 ≤ weight seed)
    (fits : Seed → Candidate → ℕ → Bool) (cutoff : Candidate → ℕ)
    (contained : accepted ⊆ seeds)
    (persistsBack : ∀ seed candidate earlier later, earlier ≤ later →
      fits seed candidate later = true → fits seed candidate earlier = true)
    (hasWitness : ∀ seed ∈ accepted, ∃ candidate ∈ candidates,
      ∃ time, cutoff candidate ≤ time ∧ fits seed candidate time = true) :
    (∑ seed ∈ accepted, weight seed) ≤
      ∑ candidate ∈ candidates,
        ∑ seed ∈ seeds.filter (fun seed => fits seed candidate (cutoff candidate) = true),
          weight seed := by sorry
