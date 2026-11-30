-- Prove2me | Theorems.hex_b2.hex_4c.Thm_GlobalTheory_LKTrip_Example_a_ex_one
-- name    : GlobalTheory.LKTrip.Example.a_ex_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:06:27.211323+00:00
-- url     : https://prove2.me/theorems/b24c0694-9f98-44ff-b6ed-06a1f7c6b633
-- title:
--   Example: a ex one
-- statement:
--   The Example construction uses the a ex one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L953-L956
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L953-L956

import Mathlib
import Definitions.hex_64.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCyclotomicExtensionQI
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix IsDedekindDomain
open scoped TensorProduct RestrictedProduct
open GlobalTheory GlobalTheory.LKTrip
attribute [instance] HTGroup.fieldF HTGroup.numF HTGroup.cmF HTGroup.ringC HTGroup.algC HTGroup.algQC
  HTGroup.towerC HTGroup.finC HTGroup.centralC HTGroup.simpleC
open GlobalTheory.LKTrip.Example

theorem GlobalTheory.LKTrip.Example.a_ex_one : (ex 1 one_ne_zero).a = 1 := by sorry
