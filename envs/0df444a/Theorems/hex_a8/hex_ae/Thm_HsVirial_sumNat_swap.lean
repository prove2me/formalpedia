-- Prove2me | Theorems.hex_a8.hex_ae.Thm_HsVirial_sumNat_swap
-- name    : HsVirial.sumNat_swap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:22:42.957163+00:00
-- url     : https://prove2.me/theorems/a8ae2b8e-dd39-5fa0-a80e-8984b43a0e6a
-- title:
--   Hs Virial: sum Nat swap
-- statement:
--   The Hs Virial construction uses the sum Nat swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L76-L101
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L76-L101

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
set_option autoImplicit true
open HsVirial

theorem HsVirial.sumNat_swap {X Y : Type} (xs : List X) (ys : List Y)
    (f : X -> Y -> Nat) :
    sumNat (xs.map (fun x => sumNat (ys.map (f x)))) =
      sumNat (ys.map (fun y => sumNat (xs.map (fun x => f x y)))) := by sorry
