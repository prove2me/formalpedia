-- Prove2me | Theorems.hex_93.hex_a4.Thm_Besicovitch_existsUnique_fixedPoint_mem
-- name    : Besicovitch.existsUnique_fixedPoint_mem
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:53:14.382046+00:00
-- url     : https://prove2.me/theorems/93a4f42a-4ec3-5c50-a4a2-5459b32263f2
-- title:
--   Besicovitch: exists Unique fixed Point mem
-- statement:
--   A contraction preserving a complete nonempty set has exactly one fixed point in that set.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/Krawczyk.lean#L30-L47
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/Krawczyk.lean#L30-L47

module
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
set_option autoImplicit false
@[expose] public section
public section
open Function NNReal Set
open Besicovitch
variable {E : Type*} [MetricSpace E] {K : ℝ≥0} {T : E → E} {box : Set E}

theorem Besicovitch.existsUnique_fixedPoint_mem (hbox : box.Nonempty) (hcomplete : IsComplete box)
    (hmaps : MapsTo T box box)
    (hcontract : ContractingWith K (hmaps.restrict T box box)) :
    ∃! x, x ∈ box ∧ IsFixedPt T x := by sorry
