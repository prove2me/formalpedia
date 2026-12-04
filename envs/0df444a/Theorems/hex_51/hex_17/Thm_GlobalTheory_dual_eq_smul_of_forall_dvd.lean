-- Prove2me | Theorems.hex_51.hex_17.Thm_GlobalTheory_dual_eq_smul_of_forall_dvd
-- name    : GlobalTheory.dual_eq_smul_of_forall_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:48:30.706479+00:00
-- url     : https://prove2.me/theorems/5117e3e3-ccb5-59b4-a460-b1acb72ea89a
-- title:
--   Global Theory: dual eq smul of forall dvd
-- statement:
--   The Global Theory construction uses the dual eq smul of forall dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualEqSmulOfForallDvd.lean#L7-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualEqSmulOfForallDvd.lean#L7-L28

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_dd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CobOneEqZeroOfConnecting
import Definitions.hex_b9.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualEqSmulOfForallDvd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup
open GlobalTheory

theorem GlobalTheory.dual_eq_smul_of_forall_dvd :
    ∀ (O M : Type) [CommRing O] [AddCommGroup M] [Module O M] (a : O), (∀ x : O, a * x = 0 → x = 0) →
      ∀ l : Module.Dual O M, (∀ w, a ∣ l w) → ∃ l' : Module.Dual O M, l = a • l' := by sorry
