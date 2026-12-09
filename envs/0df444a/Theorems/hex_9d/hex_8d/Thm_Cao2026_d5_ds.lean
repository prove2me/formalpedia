-- Prove2me | Theorems.hex_9d.hex_8d.Thm_Cao2026_d5_ds
-- name    : Cao2026.d5_ds
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:46:40.779795+00:00
-- url     : https://prove2.me/theorems/9d8df044-b55b-5303-aaab-00afa5a0abb3
-- title:
--   $D_5$ is doubly stochastic
-- statement:
--   $D_5=A_5/16$ is doubly stochastic.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Section 3, after (8)

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem d5_ds : D5 ∈ doublyStochastic ℝ (Fin 5) := by sorry

end Cao2026
