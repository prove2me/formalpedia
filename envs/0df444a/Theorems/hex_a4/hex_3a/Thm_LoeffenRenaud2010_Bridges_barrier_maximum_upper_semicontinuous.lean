-- Prove2me | Theorems.hex_a4.hex_3a.Thm_LoeffenRenaud2010_Bridges_barrier_maximum_upper_semicontinuous
-- name    : LoeffenRenaud2010.Bridges.barrier_maximum_upper_semicontinuous
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T11:00:56.967736+00:00
-- url     : https://prove2.me/theorems/a43a8b40-7275-5dc3-924c-63971cc98a73
-- title:
--   Greatest maximiser for an upper semicontinuous coefficient above its tail limit
-- statement:
--   Use upper semicontinuity on a compact interval and a finite point strictly above the limiting coefficient.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.barrier_maximum_upper_semicontinuous (F : ℝ → ℝ) (L : ℝ)
    (hC : UpperSemicontinuousOn F (Ici 0))
    (hF : Tendsto F atTop (𝓝 L))
    (hcross : ∃ x ≥ (0 : ℝ), L < F x) :
    let M := {x : ℝ | 0 ≤ x ∧ ∀ y ≥ (0 : ℝ), F y ≤ F x}
    IsGreatest M (sSup M) := by
  sorry
