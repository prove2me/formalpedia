-- Prove2me | Theorems.hex_d5.hex_25.Thm_RoulletRioul2026_phi3_strictAnti
-- name    : RoulletRioul2026.phi3_strictAnti
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T18:07:31.304558+00:00
-- url     : https://prove2.me/theorems/d5253c36-9d9d-5099-866a-756448dcd003
-- title:
--   phi_3 is strictly decreasing on [0, 1]
-- statement:
--   phi_3 is strictly decreasing on [0, 1].
-- source:
--   A. Roullet and O. Rioul, A Disproof of the Jog-Anantharam Conjecture on Mrs. Gerber's Lemma, arXiv:2612.21934 (2026), Section IV-A

import Definitions.hex_35.hex_c9.Def_RoulletRioul2026_Defs
import Mathlib

namespace RoulletRioul2026

open Real Set Filter Topology

theorem phi3_strictAnti : StrictAntiOn phi3 (Icc 0 1) := by
  sorry

end RoulletRioul2026
