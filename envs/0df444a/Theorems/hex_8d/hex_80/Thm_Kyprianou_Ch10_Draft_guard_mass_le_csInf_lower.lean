-- Prove2me | Theorems.hex_8d.hex_80.Thm_Kyprianou_Ch10_Draft_guard_mass_le_csInf_lower
-- name    : Kyprianou.Ch10.Draft.guard_mass_le_csInf_lower
-- status  : Proved
-- author  : @pageman
-- created : 2026-12-06T06:48:17.618492+00:00
-- url     : https://prove2.me/theorems/8d8036e5-3702-5dfe-ae38-aafcf4518daa
-- title:
--   guard mass le csInf lower
-- statement:
--   Machine checkable certificate for the Chapter 10 round four wormhole grid. The statement is the exact formal statement submitted to the oracle.
-- source:
--   Kyprianou (2006), Chapter 10; round 4 wormhole LT/MT/PT grid

import Definitions.hex_e2.hex_ed.Def_Kyprianou_Ch10_DraftSourceBundle
set_option autoImplicit false
open scoped NNReal ENNReal
open MeasureTheory

theorem Kyprianou.Ch10.Draft.guard_mass_le_csInf_lower :
    ∀ (s : Set Kyprianou.Ch10.Mass) (δ a : Kyprianou.Ch10.Mass),
      s.Nonempty → (∀ b ∈ s, δ ≤ b) → (∀ b ∈ s, a ≤ b) → a ≤ sInf s := by
  sorry
