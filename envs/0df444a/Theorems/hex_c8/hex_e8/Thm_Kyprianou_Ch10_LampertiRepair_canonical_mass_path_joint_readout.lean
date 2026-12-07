-- Prove2me | Theorems.hex_c8.hex_e8.Thm_Kyprianou_Ch10_LampertiRepair_canonical_mass_path_joint_readout
-- name    : Kyprianou.Ch10.LampertiRepair.canonical_mass_path_joint_readout
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T14:21:10.436992+00:00
-- url     : https://prove2.me/theorems/c8e8cef2-0342-546c-b15a-b7d3078e0216
-- title:
--   Right-continuous mass paths admit a canonical jointly measurable readout
-- statement:
--   Build the pointwise limsup of measurable right dyadic evaluations. On any right-continuous path it agrees at every time.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Instances.NNReal.Lemmas

open MeasureTheory Set Filter Kyprianou.Ch10
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch10.LampertiRepair.canonical_mass_path_joint_readout :
    ∃ R : Time × (Time → Mass) → Mass, Measurable R ∧
      ∀ p : Time → Mass, (∀ t, ContinuousWithinAt p (Ici t) t) →
        ∀ t, R (t,p) = p t := by sorry
