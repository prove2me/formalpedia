-- Prove2me | Theorems.hex_b8.hex_59.Thm_HsVirial_sumInt_pair_zero
-- name    : HsVirial.sumInt_pair_zero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:23:04.292763+00:00
-- url     : https://prove2.me/theorems/b8599f4b-41ae-5ba8-a078-a5ca3d5ae093
-- title:
--   Hs Virial: sum Int pair zero
-- statement:
--   The Hs Virial construction uses the sum Int pair zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L286-L295
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean#L286-L295

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
import Definitions.hex_44.hex_59.Def_NBCVolume
set_option autoImplicit true
open HsVirial

theorem HsVirial.sumInt_pair_zero {A : Type} (pairs : List (A × A))
    (size : A -> Nat)
    (opposite : forall p : A × A,
      paritySign (size p.1) + paritySign (size p.2) = 0) :
    sumInt (pairs.flatMap (fun p =>
      [paritySign (size p.1), paritySign (size p.2)])) = 0 := by sorry
