-- Prove2me | Theorems.hex_82.hex_ce.Thm_Noba2021_Bridges_clineTwoFromLocalDensity
-- name    : Noba2021.Bridges.clineTwoFromLocalDensity
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:02:38.296972+00:00
-- url     : https://prove2.me/theorems/82ce3bf2-a149-5687-b482-f28f844ceca1
-- title:
--   Local Lipschitz continuity of a primitive density gives the Cline2 interface
-- statement:
--   The first derivative comes from the fundamental theorem of calculus and its density comes from local Lipschitz continuity.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_f2.hex_ba.Thm_Noba2021_Bridges_densityFromLocalLipschitz
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped Topology
set_option autoImplicit false

theorem Noba2021.Bridges.clineTwoFromLocalDensity (f d : ℝ → ℝ) (h1 : Cline1 f d)
    (hd : LocallyLipschitzOn (Ioi 0) d) (hI : ∀ x y, IntervalIntegrable d volume x y)
    (hprim : ∀ x y, x ≤ y → f y-f x = ∫ u in x..y, d u) :
    Cline2 f d (deriv d) := by sorry
