-- Prove2me | Theorems.hex_d6.hex_11.Thm_HsVirial_sumNat_map_congr
-- name    : HsVirial.sumNat_map_congr
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:21:39.158141+00:00
-- url     : https://prove2.me/theorems/d611b413-82b3-50ef-ab42-4882e5d97335
-- title:
--   Hs Virial: sum Nat map congr
-- statement:
--   The Hs Virial construction uses the sum Nat map congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L38-L44
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L38-L44

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
set_option autoImplicit true
open HsVirial

theorem HsVirial.sumNat_map_congr {X : Type} {xs : List X} {f g : X -> Nat}
    (h : forall x, f x = g x) :
    sumNat (xs.map f) = sumNat (xs.map g) := by sorry
