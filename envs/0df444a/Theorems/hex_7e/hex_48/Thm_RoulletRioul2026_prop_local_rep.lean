-- Prove2me | Theorems.hex_7e.hex_48.Thm_RoulletRioul2026_prop_local_rep
-- name    : RoulletRioul2026.prop_local_rep
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T16:49:46.718099+00:00
-- url     : https://prove2.me/theorems/7e48ae3a-a0f3-5277-a3dc-e1774eb6f02a
-- title:
--   Proposition 2: local representation of f_3
-- statement:
--   There is epsilon_0 > 0 such that for x, y in (ln 3 - epsilon_0, ln 3), f_3(x, y) = phi_3(phi_3^-1(x) phi_3^-1(y)).
-- source:
--   A. Roullet and O. Rioul, A Disproof of the Jog-Anantharam Conjecture on Mrs. Gerber's Lemma, arXiv:2612.21934 (2026), Proposition 2

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib

namespace RoulletRioul2026

open Real Set Filter Topology

theorem prop_local_rep :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ x ∈ Ioo (log 3 - ε₀) (log 3), ∀ y ∈ Ioo (log 3 - ε₀) (log 3),
      minOutEnt (ZMod 3) x y = phi3 (phi3inv x * phi3inv y) := by
  sorry

end RoulletRioul2026
