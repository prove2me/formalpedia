-- Prove2me | Theorems.hex_51.hex_75.Thm_cert246Data_moment_rows_level_11
-- name    : cert246Data.moment_rows_level_11
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:16:17.651891+00:00
-- url     : https://prove2.me/theorems/5175b375-9ee9-5da8-bafb-d381300fbf82
-- title:
--   Active moment recurrence at level 11 for all 272 signature rows
-- statement:
--   For each signature row $0\leq t<272$, the active entries of the level 11 moment table pass the recurrence check against the level 10 table. The starting offset of the row is $t(t+1)/2$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Checks/Workers and Kernel/Moments.lean. Individual row proofs grouped into one theorem.

import Definitions.hex_ca.hex_3d.Def_PG246_Level10Data
import Definitions.hex_6c.hex_11.Def_PG246_Level11Data
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_rows_level_11 (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift11 cert246Data.nilLevelPmask11 cert246Data.nilLevelWidth11 cert246Data.nilLevelMask11 cert246Data.nilLevelShift10 cert246Data.nilLevelPmask10 cert246Data.nilLevelWidth10 cert246Data.nilLevelMask10 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 11 cert246Data.nilLevelT11 cert246Data.nilLevelT10 t (t + 1) (t * (t + 1) / 2) = true := by sorry
