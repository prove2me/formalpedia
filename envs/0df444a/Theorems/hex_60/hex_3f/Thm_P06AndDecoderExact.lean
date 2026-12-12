-- Prove2me | Theorems.hex_60.hex_3f.Thm_P06AndDecoderExact
-- name    : P06AndDecoderExact
-- status  : Proved
-- author  : @hao jia
-- created : 2026-12-12T05:21:48.840288+00:00
-- url     : https://prove2.me/theorems/603fec9a-c041-55ea-8bfc-7729561358d5
-- title:
--   Exact Strong Decode Cost for Standard and Prefix-Guarded AND
-- statement:
--   For all ordinary characteristic-two commutative rings, the standard AND clause slots satisfy the degree-two strong decode identity y+d₁+v*d₂+d₃=vt, and the prefix-guarded slots satisfy the degree-one identity y+d₁+guardedD₂+d₃=vt. No scalar-affine decoder from the constant, three literal inputs, all three standard clause violations, and all three Boolean slots can represent vt: already at y=1 the four Boolean input corners rule out such a decoder. The standard and guarded clause systems have identical Boolean models. The product is not a constant, so the guarded minimum is exactly one.
-- source:
--   Comparison of standard and prefix-guarded AND slots over characteristic two, 11 December 2026.

import Definitions.hex_23.hex_60.Def_P06AndDecoder

theorem P06AndDecoderExact : (∀ (R : Type) (o : P06AndDecoder.F2Ops R) (y v t : R),
      P06AndDecoder.standardDecode o y v t = o.m v t ∧ P06AndDecoder.guardedDecode o y v t = o.m v t) ∧
    (∀ a : Fin 10 → Bool, ¬ ∀ y v t : Bool, P06AndDecoder.affineDecode a y v t = (v && t)) ∧
    (∀ c : Bool, ¬ ∀ v t : Bool, c = (v && t)) ∧
    (∀ y v t : Bool, P06AndDecoder.standardModels y v t = P06AndDecoder.guardedModels y v t) := by sorry
