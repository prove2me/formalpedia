-- Prove2me | Theorems.hex_b7.hex_3e.Thm_Kyprianou_Ch10_SupremumRepair_bounded_probability_root_classification
-- name    : Kyprianou.Ch10.SupremumRepair.bounded_probability_root_classification
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T15:28:34.509274+00:00
-- url     : https://prove2.me/theorems/b73ee904-a8c5-5440-958f-26b76d3c67a8
-- title:
--   The bounded population probability is one precisely outside supercriticality
-- statement:
--   Check the root at unit initial mass, and use the exact equivalence between a positive root and the supercritical derivative condition.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (populationSup MechanismGrows)

theorem Kyprianou.Ch10.SupremumRepair.bounded_probability_root_classification
    {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω) (T : Mechanism.Parameters)
    (hk : T.killing = 0) (hg : MechanismGrows T)
    (h : ∀ x : Time, 0 < x → Y.law x {w | populationSup Y w < ⊤} =
      Immigration.expNegExtended (Progeny.rightmostRoot (Mechanism.psi T) * (x : Mass))) :
    (∀ x : Time, 0 < x → Y.law x {w | populationSup Y w < ⊤} = 1) ↔
      ¬ SupercriticalMechanism (Mechanism.psi T) := by sorry
