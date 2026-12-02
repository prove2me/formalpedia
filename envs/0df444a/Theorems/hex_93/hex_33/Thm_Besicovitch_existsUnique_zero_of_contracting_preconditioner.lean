-- Prove2me | Theorems.hex_93.hex_33.Thm_Besicovitch_existsUnique_zero_of_contracting_preconditioner
-- name    : Besicovitch.existsUnique_zero_of_contracting_preconditioner
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T08:53:14.742071+00:00
-- url     : https://prove2.me/theorems/93333eb3-1e73-5760-a4ad-0ecd465cfaed
-- title:
--   Besicovitch: exists Unique zero of contracting preconditioner
-- statement:
--   A certified preconditioned contraction isolates a unique zero of `F` in `box`.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/Krawczyk.lean#L57-L73
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Certificates/Krawczyk.lean#L57-L73

module
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Topology.MetricSpace.Contracting
public import Definitions.hex_a6.hex_cf.Def_Besicovitch_Certificates_Krawczyk
set_option autoImplicit false
@[expose] public section
public section
open Function NNReal Set
open Besicovitch
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {K : ℝ≥0} {F T : E → E} {R : E →ₗ[ℝ] E} {box : Set E}

theorem Besicovitch.existsUnique_zero_of_contracting_preconditioner (hbox : box.Nonempty)
    (hcomplete : IsComplete box) (hmaps : MapsTo T box box)
    (hcontract : ContractingWith K (hmaps.restrict T box box))
    (hupdate : ∀ x ∈ box, T x = x - R (F x)) (hR : Injective R) :
    ∃! x, x ∈ box ∧ F x = 0 := by sorry
