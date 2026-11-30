-- Prove2me | Theorems.hex_58.hex_e8.Thm_ValueAwareRR_normalizedLossRatio_lower_bound
-- name    : ValueAwareRR.normalizedLossRatio_lower_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T08:58:13.451448+00:00
-- url     : https://prove2.me/theorems/58e89cd5-b6f6-407d-bbf0-608cb341e7e1
-- title:
--   Value Aware RR: normalized Loss Ratio lower bound
-- statement:
--   The Value Aware RR construction uses the normalized Loss Ratio lower bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ipitchford/random-reshuffling-baseline-policy/blob/f25d574a8febb0fe2120e592101983e2a0d97c93/ValueAwareRR/ProxyCounterexample.lean#L728-L731
-- source:
--   https://github.com/ipitchford/random-reshuffling-baseline-policy/blob/f25d574a8febb0fe2120e592101983e2a0d97c93/ValueAwareRR/ProxyCounterexample.lean#L728-L731

import Mathlib
import Definitions.hex_ab.hex_54.Def_ValueAwareRR_ProxyCounterexample
set_option autoImplicit true
open ValueAwareRR

theorem ValueAwareRR.normalizedLossRatio_lower_bound (m : ℚ) (hm : 2 ≤ m) :
    4 * m ^ 2 ≤ normalizedLossRatio m := by sorry
