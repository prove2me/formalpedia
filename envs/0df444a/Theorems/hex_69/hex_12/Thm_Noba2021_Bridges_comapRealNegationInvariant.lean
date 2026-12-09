-- Prove2me | Theorems.hex_69.hex_12.Thm_Noba2021_Bridges_comapRealNegationInvariant
-- name    : Noba2021.Bridges.comapRealNegationInvariant
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T18:36:42.096407+00:00
-- url     : https://prove2.me/theorems/69122d45-16ce-5406-91ab-819ec2a3e396
-- title:
--   A real coordinate generates the same sigma-algebra after negation
-- statement:
--   Negation is a measurable involution, so both coordinate sigma-algebras coincide.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false

theorem Noba2021.Bridges.comapRealNegationInvariant {Ω : Type} (f : Ω → ℝ) :
    MeasurableSpace.comap (fun ω => -f ω) inferInstance = MeasurableSpace.comap f inferInstance := by sorry
