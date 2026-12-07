-- Prove2me | Theorems.hex_84.hex_61.Thm_Kyprianou_Ch10_Grey_positive_root_iff_supercritical
-- name    : Kyprianou.Ch10.Grey.positive_root_iff_supercritical
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:08:12.457651+00:00
-- url     : https://prove2.me/theorems/84614349-0ac0-5621-ab36-de4279ac0c71
-- title:
--   The largest branching root is positive exactly in the supercritical case
-- statement:
--   A positive root has a negative midpoint, and any strictly negative point must lie below the largest root of the growing mechanism. The secant criterion identifies supercriticality.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)

theorem Kyprianou.Ch10.Grey.positive_root_iff_supercritical (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hg : MechanismGrows T) :
    (0 < Progeny.rightmostRoot (Mechanism.psi T)) ↔
      SupercriticalMechanism (Mechanism.psi T) := by sorry
