-- Prove2me | Theorems.hex_d4.hex_46.Thm_PrimeGap186_trial_fragment_density_on_mesh
-- name    : PrimeGap186.trial_fragment_density_on_mesh
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T11:39:29.255276+00:00
-- url     : https://prove2.me/theorems/d446e948-8357-508d-b764-541bcc2ced60
-- title:
--   Fragment law and Dickman density in the three energy tables
-- statement:
--   For each of the three energy cutoffs, represent the one-coordinate physical masses in mesh units by a function equal to one up to the cutoff and satisfying the integrated Dickman delay equation up to three times that cutoff. The factor outside the integral is the mesh width. Below the cutoff the event is written without the redundant tail condition.
-- source:
--   Energy subgoal of Input 3 for the bounded prime gap 186 mission. https://prove2.me/theorems/99ed0cf2-3720-5941-879a-3efa3471dec5 . Trial definitions adapted from OpenAI/PrimeGaps186.

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
open MeasureTheory

namespace PrimeGap186

theorem trial_fragment_density_on_mesh :
    let W := fun (k : ℕ) (j : Fin 98264) =>
      if j.val < k then (trialPhysicalMeasure {x | trialCellIndex x = j.val}).toReal else
      (trialPhysicalMeasure {x : FiniteMeasure ℝ | trialCellIndex x = j.val ∧
        (x : Measure ℝ) (Set.Ioi ((k : ℝ) * (trialMesh : ℝ))) = 0}).toReal
    ∀ k ∈ ({68225,49152,46580} : Finset ℕ), ∃ ρ : ℝ → ℝ,
      (∀ x ∈ Set.Icc (0:ℝ) (k:ℝ), ρ x = 1) ∧
      (∀ a b : ℝ, (k:ℝ) ≤ a → a ≤ b → b ≤ 3*(k:ℝ) →
        ρ b = ρ a - ∫ u in a..b, ρ (u-k) / u) ∧
      ∀ j : Fin 98264, W k j = (trialMesh : ℝ) *
        ∫ x in (j.val:ℝ)..(j.val:ℝ)+1, ρ x := by sorry

end PrimeGap186
