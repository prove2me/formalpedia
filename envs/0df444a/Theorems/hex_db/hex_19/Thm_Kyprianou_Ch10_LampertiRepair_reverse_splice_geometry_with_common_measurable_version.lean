-- Prove2me | Theorems.hex_db.hex_19.Thm_Kyprianou_Ch10_LampertiRepair_reverse_splice_geometry_with_common_measurable_version
-- name    : Kyprianou.Ch10.LampertiRepair.reverse_splice_geometry_with_common_measurable_version
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T10:31:00.527271+00:00
-- url     : https://prove2.me/theorems/db199a0d-2b60-531d-803e-8416f3a28975
-- title:
--   The reverse population admits a common measurable version with both endpoint marks
-- statement:
--   Observe the zero clock rationally and correct a single measurable null set. All times agree almost surely and terminal absorption then holds pointwise.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

open MeasureTheory ProbabilityTheory Set Filter Function Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.reverse_splice_geometry_with_common_measurable_version {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (U : Time → Ω → Mass) (hU : Measurable (fun u : Time × Ω => U u.1 u.2))
    (L : Ω → Mass) (Z : Ω → Bool) (x : Time) (hx : 0 < x)
    (hGeom : ∀ᵐ w ∂P, U 0 w = (x : Mass) ∧
      (∀ t : Time, (t : Mass) < L w → U t w ≠ 0 ∧ U t w ≠ ⊤) ∧
      (∀ t : Time, L w ≤ (t : Mass) → U t w = if Z w then 0 else ⊤)) :
    ∃ (V : Time → Ω → Mass) (L' L₀ : Ω → Mass) (Z' : Ω → Bool),
      Measurable (fun u : Time × Ω => V u.1 u.2) ∧ Measurable L₀ ∧
      (∀ᵐ w ∂P, (∀ t, V t w = U t w) ∧ L' w = L w ∧ Z' w = Z w) ∧
      (∀ w, V 0 w = (x : Mass)) ∧
      (∀ w, L₀ w = if Z' w then L' w else ⊤) ∧
      (∀ w (t : Time), (t : Mass) < L' w → V t w ≠ 0 ∧ V t w ≠ ⊤) ∧
      (∀ w (t : Time), L' w ≤ (t : Mass) → V t w = if Z' w then 0 else ⊤) ∧
      (∀ w (t : Time), L₀ w ≠ ⊤ → V t w ≠ ⊤) ∧
      (∀ w (a b : Time), a ≤ b → V a w = ⊤ → V b w = ⊤) ∧
      (∀ w (t : Time), V t w = 0 ↔ L₀ w ≤ (t : Mass)) := by sorry
