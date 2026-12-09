-- Prove2me | Theorems.hex_ca.hex_74.Thm_BB5_S4_lower_bound
-- name    : BB5.S4_lower_bound
-- status  : Proved
-- author  : @ichxorya
-- created : 2026-12-09T16:33:53.382398+00:00
-- url     : https://prove2.me/theorems/ca741d0b-fa8d-57e5-9ac6-237a3652568e
-- title:
--   Lower bound $S(4) \ge 107$
-- statement:
--   The maximum-shifts Busy Beaver function satisfies $S(4) \ge 107$: some 4-state, 2-symbol Turing machine started on the all-zero tape halts after exactly $107$ steps. The final halting transition is counted. A witness is Brady's champion `1RB1LB_1LA0LC_---1LD_1RD0RA`.
--
--   Here $S(n)$ is `FCP.BusyBeaver.BB n`, the supremum of the halting times of $n$-state machines from the blank tape.
-- source:
--   The bbchallenge Collaboration, Determination of the fifth Busy Beaver value, arXiv:2509.12337, Theorem 6.3 (S(4) = 107; confirms A. Brady, Math. Comp. 40 (1983)); Coq-BB5 https://github.com/ccz181078/Coq-BB5

import Mathlib
import Definitions.hex_06.hex_a4.Def_FCP_BusyBeaver

namespace BB5

/-- Lower bound for the fourth Busy Beaver value: S(4) ≥ 107, witnessed by Brady's
4-state champion `1RB1LB_1LA0LC_---1LD_1RD0RA`. -/
theorem S4_lower_bound : 107 ≤ FCP.BusyBeaver.BB 4 := by
  sorry

end BB5
