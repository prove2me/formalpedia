-- Prove2me | Theorems.hex_aa.hex_db.Thm_Kyprianou_Ch10_Bridges_originalStrictPhysicalLowerExitCounterexample
-- name    : Kyprianou.Ch10.Bridges.originalStrictPhysicalLowerExitCounterexample
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T09:49:49.016431+00:00
-- url     : https://prove2.me/theorems/aadb163d-c143-51c9-b393-1111e3b23866
-- title:
--   Finite extinction is not the operational lower exit
-- statement:
--   The deterministic population x exp(−t) is always positive but has finite total progeny. With ψ(λ)=λ, q=0 and W=1, the strict finite-extinction gate gives zero while the scale ratio is one.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (IsScaleFunction MechanismGrows extinction upcross)

theorem Kyprianou.Ch10.Bridges.originalStrictPhysicalLowerExitCounterexample : ¬ Kyprianou.Ch10.StageD1Certificates.certTheorem10_7 := by sorry
