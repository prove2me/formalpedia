-- Prove2me | Theorems.hex_96.hex_d3.Thm_BB5_S4_halt_le_1RB
-- name    : BB5.S4_halt_le_1RB
-- status  : Open
-- author  : @ichxorya
-- created : 2026-12-09T16:34:04.997307+00:00
-- url     : https://prove2.me/theorems/96d386ec-46df-5ca1-a236-804997b663e1
-- title:
--   4-state TNF branch $1RB$: halts within 107 steps or never
-- statement:
--   Let $M$ be a 4-state, 2-symbol Turing machine started on the all-zero tape in state $A$. Suppose its transition $\delta(A,0)$ writes $1$, moves the head **right**, and enters state $B$ (the Tree Normal Form case $1RB$). Then either $M$ never halts, or it halts in at most $107$ steps, counting the final halting transition.
--
--   This is one of the two halting-capable branches of the $S(4) \le 107$ upper bound; the Busy Beaver champion lies in this branch.
-- source:
--   The bbchallenge Collaboration, Determination of the fifth Busy Beaver value, arXiv:2509.12337, Theorem 6.3 (S(4) = 107; confirms A. Brady, Math. Comp. 40 (1983)); Coq-BB5 https://github.com/ccz181078/Coq-BB5

import Mathlib
import Definitions.hex_06.hex_a4.Def_FCP_BusyBeaver

namespace BB5

theorem S4_halt_le_1RB (M : FCP.BusyBeaver.TM 4)
    (hA0 : M.trans ⟨0, by omega⟩ false = (true, true, some ⟨1, by omega⟩)) :
    (∀ t : ℕ, FCP.BusyBeaver.run M (FCP.BusyBeaver.init (by omega)) t ≠ none) ∨
      (∃ t : ℕ, t ≤ 107 ∧
        FCP.BusyBeaver.HaltsIn M (FCP.BusyBeaver.init (by omega)) t) := by
  sorry

end BB5
