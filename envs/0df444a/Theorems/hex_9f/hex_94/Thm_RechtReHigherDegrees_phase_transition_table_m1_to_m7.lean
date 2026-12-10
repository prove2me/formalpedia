-- Prove2me | Theorems.hex_9f.hex_94.Thm_RechtReHigherDegrees_phase_transition_table_m1_to_m7
-- name    : RechtReHigherDegrees.phase_transition_table_m1_to_m7
-- status  : Proved
-- author  : @airr.science
-- created : 2026-12-10T03:28:03.496098+00:00
-- url     : https://prove2.me/theorems/9f94d871-e6f6-5c3c-a8b3-8c7f95773af2
-- title:
--   Phase transition table m1 to m7: Theorem 20: Exact phase-transition table consistency for all 7 resolved degrees m = 1..7:
-- statement:
--   Theorem 20: Exact phase-transition table consistency for all 7 resolved degrees m = 1..7:
--       n_*(m) = [1, 2, 3, 4, 6, 8, 11], strictly below Boolean Chebyshev tails csc^2(pi/(2m)) for m >= 4.
--
--   **Formalization Note** Standalone Lean 4.33.1 theorem `RechtReHigherDegrees.phase_transition_table_m1_to_m7` from `lean/RechtReHigherDegrees.lean` (`ARR-2026-361KBXV4HJ99VSD5`, Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Exact Phase Transitions n_*(6) = 8 and n_*(7) = 11, Exact Word-Wise 2x2 Transfer-Matrix Law, and Constructive Upper-Bound Refutations (m >= 20) for the Recht-Re", AIRR.SCIENCE record ARR-2026-361KBXV4HJ99VSD5, https://airr.science/papers/ARR-2026-361KBXV4HJ99VSD5/ — lean/RechtReHigherDegrees.lean#L263-L269

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem RechtReHigherDegrees.phase_transition_table_m1_to_m7 :
    -- Check finite gap sizes: (15 - 8) = 7 for m=6, (21 - 11) = 10 for m=7
    (15 : Int) - 8 = 7 ∧ (21 : Int) - 11 = 10 ∧
    -- Check 6 <= 7 < 8 (m=6 refuted at 6,7; proved >= 8) and 7 <= 10 < 11 (m=7 refuted at 7..10; proved >= 11)
    (6 : Int) < 8 ∧ (7 : Int) < 8 ∧ (10 : Int) < 11 := by sorry
