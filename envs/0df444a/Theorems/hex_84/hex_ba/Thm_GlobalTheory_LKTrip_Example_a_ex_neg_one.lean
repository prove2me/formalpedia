-- Prove2me | Theorems.hex_84.hex_ba.Thm_GlobalTheory_LKTrip_Example_a_ex_neg_one
-- name    : GlobalTheory.LKTrip.Example.a_ex_neg_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T01:06:09.3002+00:00
-- url     : https://prove2.me/theorems/84ba7161-2cb0-503c-9d45-3602d309f854
-- title:
--   Example: a ex neg one
-- statement:
--   The Example construction uses the a ex neg one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L958-L960
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsCyclotomicExtensionQI.lean#L958-L960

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

theorem GlobalTheory.LKTrip.Example.a_ex_neg_one : (ex (-1) (by norm_num)).a = 0 := by sorry
