-- Prove2me | Theorems.hex_60.hex_37.Thm_HsVirial_indicator_mul_one
-- name    : HsVirial.indicator_mul_one
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:45.178132+00:00
-- url     : https://prove2.me/theorems/6037a63e-a8e0-5374-ac5f-f6e50b1cba53
-- title:
--   Hs Virial: indicator mul one
-- statement:
--   The Hs Virial construction uses the indicator mul one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L122-L124
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L122-L124

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
set_option autoImplicit true
open HsVirial

theorem HsVirial.indicator_mul_one (p : Bool) (a : Nat) :
    a * indicator p 1 = indicator p a := by sorry
