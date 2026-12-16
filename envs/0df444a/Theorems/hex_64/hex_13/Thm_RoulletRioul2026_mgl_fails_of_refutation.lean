-- Prove2me | Theorems.hex_64.hex_13.Thm_RoulletRioul2026_mgl_fails_of_refutation
-- name    : RoulletRioul2026.mgl_fails_of_refutation
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T18:08:14.898342+00:00
-- url     : https://prove2.me/theorems/641348c6-a711-569b-ada1-3eebc294304d
-- title:
--   Theorem 3 implies the failure of the conjecture
-- statement:
--   Assuming the strict local concavity of Theorem 3, Mrs. Gerber's lemma fails on Z_3.
-- source:
--   A. Roullet and O. Rioul, A Disproof of the Jog-Anantharam Conjecture on Mrs. Gerber's Lemma, arXiv:2612.21934 (2026), Theorem 3

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib

namespace RoulletRioul2026

open Real Set Filter Topology

theorem mgl_fails_of_refutation
    (H : ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ y ∈ Ioo (log 3 - η₀) (log 3),
      StrictConcaveOn ℝ (Ioo (log 3 - η₀) (log 3)) (fun x => minOutEnt (ZMod 3) x y)) :
    ¬ MGLHolds (ZMod 3) := by
  sorry

end RoulletRioul2026
