-- Prove2me | Theorems.hex_a8.hex_a3.Thm_Davidiuk2026Chores_table_1
-- name    : Davidiuk2026Chores.table_1
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:01:03.507634+00:00
-- url     : https://prove2.me/theorems/a8a3b3d9-f7ad-5ac4-b5a4-e7c92ab593fb
-- title:
--   Table 1: two EFX allocations, one Pareto-dominating the other
-- statement:
--   With costs (2,1), (2,4), (2,6), X = (2B, B, 3A) and Y = (A+B, A+B, A+B) are both EFX, X Pareto-dominates Y, Y is not PO and X is PO.
-- source:
--   V. Davidiuk, Y. Dementiev, A. Ignatiev, EFX and PO Allocation Exists for Two Types of Chores, arXiv:2612.15762 (2026), Table 1

import Definitions.hex_eb.hex_91.Def_Davidiuk2026Chores_Defs
import Mathlib

namespace Davidiuk2026Chores

open Finset

theorem table_1 :
    IsEFX (![2, 2, 2] : Fin 3 → ℝ) ![1, 4, 6] ![0, 0, 3] ![2, 1, 0] ∧
    IsEFX (![2, 2, 2] : Fin 3 → ℝ) ![1, 4, 6] ![1, 1, 1] ![1, 1, 1] ∧
    ParetoDominates 3 3 (![2, 2, 2] : Fin 3 → ℝ) ![1, 4, 6] ![0, 0, 3] ![2, 1, 0] ![1, 1, 1] ![1, 1, 1] ∧
    ¬ IsPO 3 3 (![2, 2, 2] : Fin 3 → ℝ) ![1, 4, 6] ![1, 1, 1] ![1, 1, 1] ∧
    IsPO 3 3 (![2, 2, 2] : Fin 3 → ℝ) ![1, 4, 6] ![0, 0, 3] ![2, 1, 0] := by
  sorry

end Davidiuk2026Chores
