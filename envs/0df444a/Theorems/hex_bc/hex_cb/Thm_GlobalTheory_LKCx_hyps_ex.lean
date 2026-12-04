-- Prove2me | Theorems.hex_bc.hex_cb.Thm_GlobalTheory_LKCx_hyps_ex
-- name    : GlobalTheory.LKCx.hyps_ex
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:05:17.441282+00:00
-- url     : https://prove2.me/theorems/bccb87b4-e47b-55ad-b70f-96144009036b
-- title:
--   LKCx: hyps ex
-- statement:
--   The LKCx construction uses the hyps ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PointsNonemptyUnitaryRankOne.lean#L245-L261
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/PointsNonemptyUnitaryRankOne.lean#L245-L261

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKCx
variable {p : ℕ} [Fact p.Prime]
open GlobalTheory.LKTrip.Example GlobalTheory.LKMid.Example

theorem GlobalTheory.LKCx.hyps_ex : IsSimple (ex 1 one_ne_zero) ∧ (∃ v, sigPosH ((ex 1 one_ne_zero).gram_herm v) = 1) ∧
    ∃ (L : (ex 1 one_ne_zero).Level) (f : (ex 1 one_ne_zero).GAf → ℂ) (K' : Subgroup (Gr (ex 1 one_ne_zero) 1))
      (f' : Gr (ex 1 one_ne_zero) 1 → ℂ), f 1 = 1 ∧ f' 1 = 1 ∧
      IsTest (MonoidHom.id _) L.K.toSubgroup L.K.toSubgroup f ∧ (∀ g, f g ≠ 0 → RegAf (ex 1 one_ne_zero) g) ∧
      IsTest (sigG (ex 1 one_ne_zero) 1) (KHT 5 (ex 1 one_ne_zero).m (ex 1 one_ne_zero).n 1 (ex 1 one_ne_zero).Fw) K' f' := by sorry
