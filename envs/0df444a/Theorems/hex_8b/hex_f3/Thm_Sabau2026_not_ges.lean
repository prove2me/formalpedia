-- Prove2me | Theorems.hex_8b.hex_f3.Thm_Sabau2026_not_ges
-- name    : Sabau2026.not_ges
-- status  : Open
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T07:35:25.244027+00:00
-- url     : https://prove2.me/theorems/8bf33fca-f9b9-549b-accb-c30abf558d21
-- title:
--   Theorem 1 consequence: no GES equilibrium for (2)
-- statement:
--   There is no point $x^*$ relative to which the network with $W,d$ of (2) is globally exponentially stable.
-- source:
--   S. Sabau, A counterexample to a conjecture on the global exponential stability of linear-threshold networks, arXiv:2612.10134v1 (2026), Theorem 1, 'Consequently'

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib

namespace Sabau2026

theorem not_ges : ¬ ∃ xs : Fin 3 → ℝ, IsGES W0 d0 xs := by sorry

end Sabau2026
