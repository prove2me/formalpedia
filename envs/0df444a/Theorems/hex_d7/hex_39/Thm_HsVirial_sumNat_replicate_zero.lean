-- Prove2me | Theorems.hex_d7.hex_39.Thm_HsVirial_sumNat_replicate_zero
-- name    : HsVirial.sumNat_replicate_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:21:41.897994+00:00
-- url     : https://prove2.me/theorems/d7390900-8c5d-57d0-9624-e43ea6bbfa2d
-- title:
--   Hs Virial: sum Nat replicate zero
-- statement:
--   The Hs Virial construction uses the sum Nat replicate zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L24-L29
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L24-L29

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
set_option autoImplicit true
open HsVirial

theorem HsVirial.sumNat_replicate_zero (n : Nat) :
    sumNat (List.replicate n 0) = 0 := by sorry
