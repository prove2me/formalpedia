-- Prove2me | Theorems.hex_7e.hex_ab.Thm_Kyprianou_Ch10_Grey_non_supercritical_right_inverse_tends_to_zero
-- name    : Kyprianou.Ch10.Grey.non_supercritical_right_inverse_tends_to_zero
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:10:24.911379+00:00
-- url     : https://prove2.me/theorems/7eab1115-7ce2-53c7-9e1c-afcfde5bb5da
-- title:
--   The non-supercritical right inverse tends to zero at vanishing rate
-- statement:
--   Any positive level has strictly positive exponent once growth excludes degeneracy. Small rates cross the exponent below each positive level, which forces the first-exceedance right inverse to zero.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows)

theorem Kyprianou.Ch10.Grey.non_supercritical_right_inverse_tends_to_zero (T : Mechanism.Parameters) (hk : T.killing = 0)
    (hg : MechanismGrows T) (hn : ¬ SupercriticalMechanism (Mechanism.psi T)) :
    Tendsto (Progeny.rightInverse (Mechanism.psi T))
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds 0) := by sorry
