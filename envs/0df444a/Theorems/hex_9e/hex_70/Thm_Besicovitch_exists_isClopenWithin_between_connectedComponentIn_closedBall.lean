-- Prove2me | Theorems.hex_9e.hex_70.Thm_Besicovitch_exists_isClopenWithin_between_connectedComponentIn_closedBall
-- name    : Besicovitch.exists_isClopenWithin_between_connectedComponentIn_closedBall
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T09:08:07.994145+00:00
-- url     : https://prove2.me/theorems/9e709bba-71b5-5cab-b3d4-f16cfdd9de9a
-- title:
--   Besicovitch: exists is Clopen Within between connected Component In closed Ball
-- statement:
--   A clopen neighborhood of a component in a closed ball remains clopen in the ambient compact
--   set when it lies in a strictly smaller ball.
--
--   Source: https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Topology/ConnectedComponent.lean#L74-L126
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/Topology/ConnectedComponent.lean#L74-L126

module
public import Mathlib.Topology.Separation.Regular
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Definitions.hex_42.hex_ed.Def_Besicovitch_Topology_ConnectedComponent
set_option autoImplicit false
@[expose] public section
public section
open Set
open Besicovitch

theorem Besicovitch.exists_isClopenWithin_between_connectedComponentIn_closedBall
    {X : Type*} [PseudoMetricSpace X] [T2Space X]
    {Q : Set X} (hQ : IsCompact Q)
    {z : X} (hzQ : z ∈ Q) {R rho : ℝ} (hR : 0 ≤ R) (hRrho : R < rho)
    (hcomponent : connectedComponentIn (Q ∩ Metric.closedBall z rho) z ⊆ Metric.ball z R) :
    ∃ H : Set X,
      connectedComponentIn (Q ∩ Metric.closedBall z rho) z ⊆ H ∧
        H ⊆ Q ∩ Metric.ball z R ∧ IsClopen ((↑) ⁻¹' H : Set Q) ∧ IsCompact H := by sorry
