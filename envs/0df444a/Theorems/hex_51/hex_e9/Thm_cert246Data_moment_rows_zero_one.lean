-- Prove2me | Theorems.hex_51.hex_e9.Thm_cert246Data_moment_rows_zero_one
-- name    : cert246Data.moment_rows_zero_one
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:39:56.098746+00:00
-- url     : https://prove2.me/theorems/51e93e00-f239-5ceb-8b21-681117403204
-- title:
--   Base and first recurrence checks for every signature row in dimension 50
-- statement:
--   For each signature row $0\leq t<272$, the initial moment table passes the base check and the level one table passes the recurrence check against level zero. Each row begins at triangular offset $t(t+1)/2$.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/LevelDefs.lean and Moments/Checks/Workers. Adapted to row-wise checks.

import Definitions.hex_f2.hex_e0.Def_PG246_FirstLevelsData
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_rows_zero_one (t : ℕ) (ht : t < 272) :
    cert246Data.nilBaseCheck cert246Data.nilLevelShift0 cert246Data.nilLevelPmask0 cert246Data.nilLevelWidth0 cert246Data.nilLevelMask0 cert246Data.sigEnc cert246Data.nilLevelT0 t (t + 1) (t * (t + 1) / 2) = true ∧
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift1 cert246Data.nilLevelPmask1 cert246Data.nilLevelWidth1 cert246Data.nilLevelMask1 cert246Data.nilLevelShift0 cert246Data.nilLevelPmask0 cert246Data.nilLevelWidth0 cert246Data.nilLevelMask0 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 1 cert246Data.nilLevelT1 cert246Data.nilLevelT0 t (t + 1) (t * (t + 1) / 2) = true := by sorry
