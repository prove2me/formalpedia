-- Prove2me | Theorems.hex_cf.hex_df.Thm_Nikodym_LowerBound_layerCard_lift_eq_cum
-- name    : Nikodym.LowerBound.layerCard_lift_eq_cum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T16:25:30.713128+00:00
-- url     : https://prove2.me/theorems/cfdf36fb-4933-5b19-846d-dbd29bfc2074
-- title:
--   Lower Bound: layer Card lift eq cum
-- statement:
--   Blueprint H03: the degree-`t` layer of `lift S` counts the elements of `S` of total degree at
--   most `t`, via the bijection `α ↦ Fin.snoc α (t - |α|)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Normalized.lean#L79-L110
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Hilbert/Normalized.lean#L79-L110

import Definitions.hex_6b.hex_47.Def_Nikodym_LowerBound_Hilbert_StandardMonomials
import Definitions.hex_1f.hex_a4.Def_Nikodym_LowerBound_Hilbert_Normalized
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open Finset
variable {K : Type*} [Field K] {d : ℕ}

theorem Nikodym.LowerBound.layerCard_lift_eq_cum (S : Set (Fin d → ℕ)) (t : ℕ) :
    layerCard (lift S) t = cum S t := by sorry
