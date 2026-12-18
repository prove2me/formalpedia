-- Prove2me | Theorems.hex_94.hex_0a.Thm_RoulletRioul2026_thm_refutation
-- name    : RoulletRioul2026.thm_refutation
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T03:52:26.735822+00:00
-- url     : https://prove2.me/theorems/940acbcc-d436-54a1-aea5-162f28f19c74
-- title:
--   Theorem 3: f_3(., y) is strictly concave near ln 3
-- statement:
--   There is eta_0 > 0 such that for every y in (ln 3 - eta_0, ln 3) the map x -> f_3(x, y) is strictly concave on (ln 3 - eta_0, ln 3).
-- source:
--   A. Roullet and O. Rioul, A Disproof of the Jog-Anantharam Conjecture on Mrs. Gerber's Lemma, arXiv:2612.21934 (2026), Theorem 3

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib

namespace RoulletRioul2026

open Real Set Filter Topology

theorem thm_refutation :
    ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ y ∈ Ioo (log 3 - η₀) (log 3),
      StrictConcaveOn ℝ (Ioo (log 3 - η₀) (log 3)) (fun x => minOutEnt (ZMod 3) x y) := by
  sorry

end RoulletRioul2026
