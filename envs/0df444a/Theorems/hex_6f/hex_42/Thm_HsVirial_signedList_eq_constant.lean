-- Prove2me | Theorems.hex_6f.hex_42.Thm_HsVirial_signedList_eq_constant
-- name    : HsVirial.signedList_eq_constant
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:01.327292+00:00
-- url     : https://prove2.me/theorems/6f42bbe0-e414-5625-9d40-670f6f1d270e
-- title:
--   Hs Virial: signed List eq constant
-- statement:
--   The Hs Virial construction uses the signed List eq constant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L253-L273
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L253-L273

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
set_option autoImplicit true
open HsVirial

theorem HsVirial.signedList_eq_constant {A : Type} (xs : List A)
    (size : A -> Nat) (rank : Nat)
    (same_sign : forall a, a ∈ xs ->
      paritySign (size a) = paritySign rank) :
    signedList xs size =
      sumInt (xs.map (fun _ => paritySign rank)) := by sorry
