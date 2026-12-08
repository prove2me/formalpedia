-- Prove2me | Theorems.hex_ac.hex_6f.Thm_Noba2018_Periodic_Bridges_finite_grid_glue_restricted_law
-- name    : Noba2018.Periodic.Bridges.finite_grid_glue_restricted_law
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T18:08:55.496612+00:00
-- url     : https://prove2.me/theorems/ac6f7912-36b6-5489-88a0-3512c1c6705d
-- title:
--   Restricted restart law on a finite stopping grid
-- statement:
--   Disjointly split the restricted event over the grid times and sum the common-law identities.
-- source:
--   Noba, Pérez, Yamazaki and Yano (2018), support for periodic dividend strategies.

import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem Noba2018.Periodic.Bridges.finite_grid_glue_restricted_law {Ω E I : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (P : Measure Ω) (ν : Measure E) (Y : I → Ω → E)
    (hY : ∀ i, Measurable (Y i)) (S : Ω → I) (J : Finset I)
    (hJ : ∀ w, S w ∈ J) (A : Set Ω) (hm : Measurable (fun w => Y (S w) w))
    (hA : ∀ i ∈ J, MeasurableSet (A ∩ {w | S w = i}))
    (hP : ∀ i ∈ J, (P.restrict (A ∩ {w | S w = i})).map (Y i) =
      P (A ∩ {w | S w = i}) • ν) :
    (P.restrict A).map (fun w => Y (S w) w) = P A • ν := by sorry
