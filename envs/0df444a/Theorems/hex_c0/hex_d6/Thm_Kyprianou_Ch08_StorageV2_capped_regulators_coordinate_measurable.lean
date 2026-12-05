-- Prove2me | Theorems.hex_c0.hex_d6.Thm_Kyprianou_Ch08_StorageV2_capped_regulators_coordinate_measurable
-- name    : Kyprianou.Ch08.StorageV2.capped_regulators_coordinate_measurable
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T12:31:45.454468+00:00
-- url     : https://prove2.me/theorems/c0d6c0aa-322c-590b-b494-7b6d03120533
-- title:
--   Two-sided Skorokhod regulators have measurable time coordinates
-- statement:
--   For a process with measurable real-time coordinates and càdlàg paths in the canonical construction, both two-sided regulator outputs have measurable coordinates. No filtration or completeness is needed.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_8f.hex_ef.Def_Kyprianou_Ch08_StorageSkorokhodCore
import Theorems.hex_36.hex_d5.Thm_Kyprianou_Ch08_StorageV2_cadlag_capped_skorokhod_fixed_point
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Filter Topology Function MeasureTheory
open Kyprianou.Ch08.StorageV2.DeterministicConstruction

/-! Adapted from the measurable iteration in the accepted Avram
positive-barrier proof (Prove2Me submission 240e94d6-648d-401d-ab3e-e97ea0c4d17d). -/

theorem Kyprianou.Ch08.StorageV2.capped_regulators_coordinate_measurable {Ω : Type} [m : MeasurableSpace Ω] (Y : Ω → ℝ → ℝ) (a : ℝ)
    (hy : ∀ ω, PathHyp (Y ω) a) (hY : ∀ t, Measurable (fun ω => Y ω t)) (t : ℝ) :
    Measurable (fun ω => Lst (Y ω) a t) ∧ Measurable (fun ω => Rst (Y ω) a t) := by sorry
