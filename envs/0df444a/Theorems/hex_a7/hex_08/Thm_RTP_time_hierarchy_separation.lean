-- Prove2me | Theorems.hex_a7.hex_08.Thm_RTP_time_hierarchy_separation
-- name    : RTP.time_hierarchy_separation
-- status  : Open
-- author  : @LG
-- created : 2026-12-06T16:19:52.085635+00:00
-- url     : https://prove2.me/theorems/a7089a0e-bb8a-55c5-8cf1-8ae1179438f5
-- title:
--   Unconditional separation: a language in $\mathrm{DTIME}(2^n \cdot n)$ outside $\mathrm{P}$
-- statement:
--   **Milestone 4.** There exists a decidable language `L` that is decidable in deterministic time $2^n \cdot n$ but not in deterministic polynomial time: `∃ L : Set (List Bool), RTP.InDTIME (fun n => 2 ^ n * n) L ∧ ¬ RTP.InP L`.
--
--   This is the deterministic time hierarchy theorem in the concrete machine model of the mission: the strongest unconditional statement of its kind. It separates *some* problem from P, but the separating language is engineered by diagonalization and is not NP-complete — the gap between this milestone and the goal theorem is exactly the content of the mission.
-- source:
--   Deterministic time hierarchy theorem (Hartmanis–Stearns 1965; statement here for the concrete TM2 model). S. A. Cook, "The complexity of theorem-proving procedures", STOC 1971, 151-158, https://doi.org/10.1145/800157.805047.

import Definitions.hex_f8.hex_ed.Def_RTP_Complexity

namespace RTP

/-- **Unconditional separation from P by the deterministic time hierarchy.** There is a
decidable language decidable in deterministic time $2^n \cdot n$ that is not decidable
in deterministic polynomial time. This is the strongest unconditional statement of its
kind available: it separates *some* decidable problem from P, but the separating
language is engineered by diagonalization and is not NP-complete — the gap between this
milestone and the goal theorem is exactly the mission. -/
theorem time_hierarchy_separation :
    ∃ L : Set (List Bool), InDTIME (fun n => 2 ^ n * n) L ∧ ¬ InP L := by
  sorry

end RTP
