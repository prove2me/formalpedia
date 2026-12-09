-- Prove2me | Theorems.hex_4b.hex_94.Thm_Cao2026_lambda4_mem_rdiep
-- name    : Cao2026.lambda4_mem_rdiep
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-09T19:45:02.83799+00:00
-- url     : https://prove2.me/theorems/4b94dd91-ffb3-5209-a7f5-6acbcbabb7e1
-- title:
--   $\Lambda(D_4)\in\mathrm{RDIEP}_4$
-- statement:
--   The spectrum of $D_4$ lies in $\mathrm{RDIEP}_4$.
-- source:
--   S. Cao, The Real and the Symmetric Doubly Stochastic Inverse Eigenvalue Problems Are Different for All n >= 4, arXiv:2612.07048v1 (2026), Proposition 2.2

import Definitions.hex_72.hex_06.Def_Cao2026_Defs
import Mathlib

namespace Cao2026

open Polynomial Matrix in
theorem lambda4_mem_rdiep : Λ4 ∈ RDIEP 4 := by sorry

end Cao2026
