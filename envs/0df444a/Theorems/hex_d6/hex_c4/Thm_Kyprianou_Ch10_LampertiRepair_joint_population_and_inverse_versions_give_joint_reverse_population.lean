-- Prove2me | Theorems.hex_d6.hex_c4.Thm_Kyprianou_Ch10_LampertiRepair_joint_population_and_inverse_versions_give_joint_reverse_population
-- name    : Kyprianou.Ch10.LampertiRepair.joint_population_and_inverse_versions_give_joint_reverse_population
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T09:56:42.529813+00:00
-- url     : https://prove2.me/theorems/d6c48582-a6b3-557e-b019-c808d4c28f9a
-- title:
--   Joint population and clock versions give a joint reverse-population readout
-- statement:
--   Compose the two measurable versions at the actual inverse when finite, and set zero at infinite inverse.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.joint_population_and_inverse_versions_give_joint_reverse_population {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Time → Ω → Mass) (H : Time × Ω → Mass) (hH : Measurable H)
    (hExact : ∀ᵐ w ∂P, ∀ t : Time, H (t,w) = Y t w)
    (T : Time × Ω → Mass) (hT : Measurable T)
    (hClock : ∀ᵐ w ∂P, ∀ s : Time, T (s,w) = Clock.inverse (Clock.occupation Y w) (s : Mass)) :
    ∃ V : Time × Ω → Mass, Measurable V ∧
      ∀ᵐ w ∂P, ∀ s : Time,
        let θ := Clock.inverse (Clock.occupation Y w) (s : Mass)
        V (s,w) = if θ = ⊤ then 0 else Y θ.toNNReal w := by sorry
