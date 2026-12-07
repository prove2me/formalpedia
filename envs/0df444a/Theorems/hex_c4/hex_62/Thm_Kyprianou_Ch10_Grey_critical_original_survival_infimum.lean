-- Prove2me | Theorems.hex_c4.hex_62.Thm_Kyprianou_Ch10_Grey_critical_original_survival_infimum
-- name    : Kyprianou.Ch10.Grey.critical_original_survival_infimum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-07T02:53:56.175025+00:00
-- url     : https://prove2.me/theorems/c462ef5b-3d92-5ef7-ae48-cce7d129367f
-- title:
--   The original critical Grey CSBP has vanishing integer-time survival infimum
-- statement:
--   The largest root is zero and the exact Grey extinction formula gives certain finite extinction. Use the proved integer-time extinction supremum and take complements.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity extinctionProbability)

theorem Kyprianou.Ch10.Grey.critical_original_survival_infimum {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hM : HasPathMarkov Y) (hCd : HasCadlagPaths Y)
    (hT : HasIdentifiedMechanism Y T) (hk : T.killing = 0)
    (hcrit : HasRightSlope (Mechanism.psi T) (0 : EReal))
    (hg : MechanismGrows T) (hG : GreyAtInfinity T) (x : Time) :
    (⨅ n : ℕ, Y.law x {w | Y.process ((n : Time)+1) w ≠ 0}) = 0 := by sorry
