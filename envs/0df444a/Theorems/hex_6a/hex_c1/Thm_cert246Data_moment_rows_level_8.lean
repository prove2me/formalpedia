-- Prove2me | Theorems.hex_6a.hex_c1.Thm_cert246Data_moment_rows_level_8
-- name    : cert246Data.moment_rows_level_8
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:10:36.56061+00:00
-- url     : https://prove2.me/theorems/6ac11fe8-b71c-5ff4-9505-fe4ffd9605ab
-- title:
--   Active moment recurrence at level eight for all 272 signature rows
-- statement:
--   For each signature row $0\leq t<272$, the active entries of the level eight moment table pass the recurrence check against the level seven table. The starting offset of the row is $t(t+1)/2$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Checks/Workers and Kernel/Moments.lean. Individual row proofs grouped into one theorem.

import Definitions.hex_4e.hex_a2.Def_PG246_Level7Data
import Definitions.hex_a0.hex_86.Def_PG246_Level8Data
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_rows_level_8 (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift8 cert246Data.nilLevelPmask8 cert246Data.nilLevelWidth8 cert246Data.nilLevelMask8 cert246Data.nilLevelShift7 cert246Data.nilLevelPmask7 cert246Data.nilLevelWidth7 cert246Data.nilLevelMask7 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 8 cert246Data.nilLevelT8 cert246Data.nilLevelT7 t (t + 1) (t * (t + 1) / 2) = true := by sorry
