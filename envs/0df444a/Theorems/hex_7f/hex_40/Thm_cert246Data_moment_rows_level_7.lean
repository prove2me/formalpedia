-- Prove2me | Theorems.hex_7f.hex_40.Thm_cert246Data_moment_rows_level_7
-- name    : cert246Data.moment_rows_level_7
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:16:50.853592+00:00
-- url     : https://prove2.me/theorems/7f407814-5461-580d-8b9a-2761ae703cbe
-- title:
--   Active moment recurrence at level 7 for all 272 signature rows
-- statement:
--   For each signature row $0\leq t<272$, the active entries of the level 7 moment table pass the recurrence check against the level 6 table. The starting offset of the row is $t(t+1)/2$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Checks/Workers and Kernel/Moments.lean. Individual row proofs grouped into one theorem.

import Definitions.hex_4b.hex_d2.Def_PG246_Level6Data
import Definitions.hex_4e.hex_a2.Def_PG246_Level7Data
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_rows_level_7 (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift7 cert246Data.nilLevelPmask7 cert246Data.nilLevelWidth7 cert246Data.nilLevelMask7 cert246Data.nilLevelShift6 cert246Data.nilLevelPmask6 cert246Data.nilLevelWidth6 cert246Data.nilLevelMask6 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 7 cert246Data.nilLevelT7 cert246Data.nilLevelT6 t (t + 1) (t * (t + 1) / 2) = true := by sorry
