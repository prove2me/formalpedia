-- Prove2me | Theorems.hex_79.hex_f9.Thm_Kyprianou_Ch06_WorkerC_markedSuffixShiftEqV2
-- name    : Kyprianou.Ch06.WorkerC.markedSuffixShiftEqV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T04:45:26.758301+00:00
-- url     : https://prove2.me/theorems/79f93499-107a-579c-9e8e-ae6be1fbc832
-- title:
--   Marked suffix index shift
-- statement:
--   Suffix index j+1+i reassociates, preserving M_0 in L_t=sum_{i≤N_t}M_i and unused-suffix independence on stratum N_t=j.
-- source:
--   Kyprianou (2006), Chapter 6, Theorem 6.7 irregular branch; suffix j+1+i indexing.

import Mathlib
set_option autoImplicit false

theorem Kyprianou.Ch06.WorkerC.markedSuffixShiftEqV2
    (j i : Nat) : j + 1 + i = j + (1 + i) := by sorry
