-- Prove2me | Theorems.hex_81.hex_75.Thm_Gambini2026_prop_small
-- name    : Gambini2026.prop_small
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-16T02:27:36.147376+00:00
-- url     : https://prove2.me/theorems/81750c39-cdfa-57e3-9190-3416aa71a7d1
-- title:
--   Proposition 4.1: v_37(s(851, 819)) = 3, against the predicted 2
-- statement:
--   v_37(s(851, 819)) = 3 and v_37(B_32) = 1; the index conditions hold for (p, a, n, k) = (37, 23, 1, 32) and the Hong and Qiu formula fails there.
-- source:
--   A. Gambini, Counterexamples to valuation formulas for Stirling numbers of the first kind, arXiv:2612.21939 (2026), Proposition 4.1

import Definitions.hex_de.hex_ec.Def_Gambini2026_Defs
import Mathlib

namespace Gambini2026

theorem prop_small :
    padicValNat 37 (Nat.stirlingFirst 851 819) = 3 ∧ padicValRat 37 (bernoulli 32) = 1 ∧
      HQAdmissible 37 23 1 32 ∧ ¬ HQPredicts 37 23 1 32 := by
  sorry

end Gambini2026
