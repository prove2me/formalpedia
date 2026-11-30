-- Prove2me | Theorems.hex_83.hex_21.Thm_PvsNP_fixed_input_replay_safe_seed_count
-- name    : PvsNP.fixed_input_replay_safe_seed_count
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-11-27T20:34:27.178938+00:00
-- url     : https://prove2.me/theorems/83215ec1-bf72-495c-8c81-fee0f14076bf
-- title:
--   Count safe random seeds for one fixed replay source
-- statement:
--   Fix a finite family of potential false inputs for one source. Suppose each discarded seed accepts some false input in that family. The number of seeds accepting the source is at most the number left after discarding them plus the summed acceptance counts of the false inputs.
-- source:
--   Fixed-input randomized replay for one-work-head truth table verification.

import Mathlib

theorem PvsNP.fixed_input_replay_safe_seed_count {Seed Word : Type*} [DecidableEq Seed]
    (sourceSeeds badSeeds : Finset Seed) (falseInputs : Finset Word)
    (accepts : Word → Finset Seed)
    (witness : ∀ z ∈ badSeeds, ∃ x ∈ falseInputs, z ∈ accepts x) :
    sourceSeeds.card ≤ (sourceSeeds \ badSeeds).card +
      ∑ x ∈ falseInputs, (accepts x).card := by sorry
