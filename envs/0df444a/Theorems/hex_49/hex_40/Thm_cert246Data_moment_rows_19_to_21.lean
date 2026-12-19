-- Prove2me | Theorems.hex_49.hex_40.Thm_cert246Data_moment_rows_19_to_21
-- name    : cert246Data.moment_rows_19_to_21
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:51:49.974146+00:00
-- url     : https://prove2.me/theorems/494096ba-7e68-596b-a870-3d8f5342f398
-- title:
--   Three consecutive moment transitions from level 18 to 21
-- statement:
--   In each of the $272$ triangular rows the packed moment tables at levels $19$, $20$ and $21$ pass their active transition checks against the immediately preceding tables.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Moments/Checks/Workers and Kernel/Moments.lean, combined for the three levels 19 to 21.

import Definitions.hex_0e.hex_13.Def_PG246_UpperData
import Mathlib.Tactic.IntervalCases
set_option maxRecDepth 8192
set_option maxHeartbeats 10000000

theorem cert246Data.moment_rows_19_to_21 (t : ℕ) (ht : t < 272) :
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift19 cert246Data.nilLevelPmask19 cert246Data.nilLevelWidth19 cert246Data.nilLevelMask19 cert246Data.nilLevelShift18 cert246Data.nilLevelPmask18 cert246Data.nilLevelWidth18 cert246Data.nilLevelMask18 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 19 cert246Data.nilLevelT19 cert246Data.nilLevelT18 t (t + 1) (t * (t + 1) / 2) = true ∧
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift20 cert246Data.nilLevelPmask20 cert246Data.nilLevelWidth20 cert246Data.nilLevelMask20 cert246Data.nilLevelShift19 cert246Data.nilLevelPmask19 cert246Data.nilLevelWidth19 cert246Data.nilLevelMask19 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 20 cert246Data.nilLevelT20 cert246Data.nilLevelT19 t (t + 1) (t * (t + 1) / 2) = true ∧
    cert246Data.nilStepTreesCheck cert246Data.nilLevelShift21 cert246Data.nilLevelPmask21 cert246Data.nilLevelWidth21 cert246Data.nilLevelMask21 cert246Data.nilLevelShift20 cert246Data.nilLevelPmask20 cert246Data.nilLevelWidth20 cert246Data.nilLevelMask20 cert246Data.sigEnc cert246Data.eraseEnc cert246Data.factT 21 cert246Data.nilLevelT21 cert246Data.nilLevelT20 t (t + 1) (t * (t + 1) / 2) = true := by sorry
