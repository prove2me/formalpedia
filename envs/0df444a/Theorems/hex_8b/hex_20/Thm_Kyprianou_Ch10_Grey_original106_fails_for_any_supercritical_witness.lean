-- Prove2me | Theorems.hex_8b.hex_20.Thm_Kyprianou_Ch10_Grey_original106_fails_for_any_supercritical_witness
-- name    : Kyprianou.Ch10.Grey.original106_fails_for_any_supercritical_witness
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T11:18:59.574439+00:00
-- url     : https://prove2.me/theorems/8b20dba4-3c79-521a-aa46-7a56de9c9982
-- title:
--   Marginal-only Corollary 10.6 fails in any witnessed supercritical Grey regime
-- statement:
--   From a population satisfying the stated marginal hypotheses, insert a positive atomless zero without changing those hypotheses. Extinction is now certain, contradicting the universal strict inequality claimed on the supercritical branch.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_30.hex_bb.Def_Kyprianou_Ch10_Core04

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (MechanismGrows GreyAtInfinity extinctionProbability)

theorem Kyprianou.Ch10.Grey.original106_fails_for_any_supercritical_witness {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hY : HasIdentifiedMechanism Y T)
    (hk : T.killing = 0) (hg : MechanismGrows T) (hG : GreyAtInfinity T)
    (hs : SupercriticalMechanism (Mechanism.psi T)) :
    ¬ Kyprianou.Ch10.StageD1Certificates.certCorollary10_6 := by sorry
