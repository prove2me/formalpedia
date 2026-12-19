-- Prove2me | Theorems.hex_6c.hex_ca.Thm_cert246Data_moment_rows_level_5
-- name    : cert246Data.moment_rows_level_5
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:12:08.047607+00:00
-- url     : https://prove2.me/theorems/6ccabf7c-07a1-5eb5-8245-bf468e66e576
-- title:
--   Active moment recurrence at level 5 for all 272 signature rows
-- statement:
--   For each signature row $0\leq t<272$, the active entries of the level 5 moment table pass the recurrence check against the level 4 table. The starting offset of the row is $t(t+1)/2$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Checks/Workers and Kernel/Moments.lean. Individual row proofs grouped into one theorem.

import Definitions.hex_62.hex_7d.Def_PG246_Level4Data
import Definitions.hex_1e.hex_6c.Def_PG246_Level5Data
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_rows_level_5 (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift5 cert246Data.nilLevelPmask5 cert246Data.nilLevelWidth5 cert246Data.nilLevelMask5 cert246Data.nilLevelShift4 cert246Data.nilLevelPmask4 cert246Data.nilLevelWidth4 cert246Data.nilLevelMask4 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 5 cert246Data.nilLevelT5 cert246Data.nilLevelT4 t (t + 1) (t * (t + 1) / 2) = true := by sorry
