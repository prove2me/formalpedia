-- Prove2me | Theorems.hex_be.hex_05.Thm_cert246Data_moment_rows_level_18
-- name    : cert246Data.moment_rows_level_18
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:10:37.825181+00:00
-- url     : https://prove2.me/theorems/be05546b-1c23-5921-918d-77b8389aa4c4
-- title:
--   Active moment recurrence at level 18 for all 272 signature rows
-- statement:
--   For each signature row $0\leq t<272$, the active entries of the level 18 moment table pass the recurrence check against the level 17 table. The starting offset of the row is $t(t+1)/2$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Checks/Workers and Kernel/Moments.lean. Individual row proofs grouped into one theorem.

import Definitions.hex_08.hex_b6.Def_PG246_Level17Data
import Definitions.hex_0e.hex_13.Def_PG246_UpperData
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_rows_level_18 (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift18 cert246Data.nilLevelPmask18 cert246Data.nilLevelWidth18 cert246Data.nilLevelMask18 cert246Data.nilLevelShift17 cert246Data.nilLevelPmask17 cert246Data.nilLevelWidth17 cert246Data.nilLevelMask17 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 18 cert246Data.nilLevelT18 cert246Data.nilLevelT17 t (t + 1) (t * (t + 1) / 2) = true := by sorry
