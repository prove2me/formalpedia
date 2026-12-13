-- Prove2me | Theorems.hex_b5.hex_8c.Thm_Davidiuk2026Chores_orientation
-- name    : Davidiuk2026Chores.orientation
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:02:52.2397+00:00
-- url     : https://prove2.me/theorems/b58c97d5-cfb6-55d2-92fc-47507e02d18a
-- title:
--   Section 6.3: condition (2) holds in one of the two type orders
-- statement:
--   With L = #{r i < 1}, G = #{r i > 1}: either n - L ≥ 1 and mA L ≤ mB (n - L), or n - G ≥ 1 and mB G ≤ mA (n - G).
-- source:
--   V. Davidiuk, Y. Dementiev, A. Ignatiev, EFX and PO Allocation Exists for Two Types of Chores, arXiv:2612.15762 (2026), Section 6.3, choosing the orientation

import Definitions.hex_eb.hex_91.Def_Davidiuk2026Chores_Defs
import Mathlib

namespace Davidiuk2026Chores

open Finset

theorem orientation (n mA mB : ℕ) (hn : 1 ≤ n) (r : Fin n → ℝ) :
    (1 ≤ n - (univ.filter fun i => r i < 1).card ∧
      mA * (univ.filter fun i => r i < 1).card ≤ mB * (n - (univ.filter fun i => r i < 1).card)) ∨
    (1 ≤ n - (univ.filter fun i => 1 < r i).card ∧
      mB * (univ.filter fun i => 1 < r i).card ≤ mA * (n - (univ.filter fun i => 1 < r i).card)) := by
  sorry

end Davidiuk2026Chores
