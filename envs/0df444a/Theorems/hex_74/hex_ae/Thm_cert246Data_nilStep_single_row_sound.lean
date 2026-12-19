-- Prove2me | Theorems.hex_74.hex_ae.Thm_cert246Data_nilStep_single_row_sound
-- name    : cert246Data.nilStep_single_row_sound
-- status  : Proved
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T18:43:39.769831+00:00
-- url     : https://prove2.me/theorems/74ae8a52-1c40-5564-91fc-766ce8372025
-- title:
--   A checked moment row determines every active entry
-- statement:
--   Suppose the single-row moment recurrence check for row $t$ succeeds starting at offset $t(t+1)/2$. For any $s\leq t$ with active signature pair $(s,t)$, the value read from the current packed tree at the triangular index of $(s,t)$ equals the recurrence value computed from the preceding tree. This holds for arbitrary tables and packing parameters.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Kernel/Moments.lean and Moments/TableSound.lean. Independent single-row proof by induction adapted for the hosted checks.

import Definitions.hex_10.hex_cd.Def_PG246_Arithmetic
open cert246Data

theorem cert246Data.nilStep_single_row_sound (cs cm cw mask ps pm pw prevMask sig erase fact level : ℕ)
    (curr prev : Lean.RArray ℕ) (s t : ℕ) (hst : s ≤ t)
    (h : nilStepTreesCheck cs cm cw mask ps pm pw prevMask sig erase fact level
      curr prev t (t+1) (t * (t+1) / 2) = true)
    (ha : nilActive level (sigCount (sigField sig s) + sigCount (sigField sig t)) = true) :
    treeAt cs cm cw mask curr (triIdx s t) =
      nilTreeEntry sig erase fact level ps pm pw prevMask prev s t := by sorry
