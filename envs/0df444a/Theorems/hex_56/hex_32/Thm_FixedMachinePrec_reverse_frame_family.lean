-- Prove2me | Theorems.hex_56.hex_32.Thm_FixedMachinePrec_reverse_frame_family
-- name    : FixedMachinePrec.reverse_frame_family
-- status  : Proved
-- author  : @kj
-- created : 2026-11-27T11:19:57.180541+00:00
-- url     : https://prove2.me/theorems/5632f3f3-4f65-4caf-9137-46c78e646301
-- title:
--   Reversing the precedence frame preserves every formula layer
-- statement:
--   When time, precedence, and topological rank are reversed together, the bounded-leaf family contains exactly the same subsets of the original ground set for every budget. This is equality of represented sets, not complementation of those sets.
-- source:
--   Auxiliary result for K. Jansen, Precedence Constraint Scheduling on a Fixed Number of Machines, 1 November 2026, arXiv:2611.09392v1, §7.1, frame conventions, and the frame conversion in the linear formula budget.

import Mathlib
import Definitions.hex_b1.hex_5d.Def_FixedMachinePrec_GenerateFamily

namespace FixedMachinePrec

theorem reverse_frame_family {N : ℕ} (p : Fin N → Fin N → Prop) [DecidableRel p] (rank : Fin N → ℕ) (hr : IsTopoRank p rank) (m k : ℕ) :
    family (fun x y => p y x) (fun x => N+1-rank x) m k = family p rank m k := by sorry

end FixedMachinePrec
