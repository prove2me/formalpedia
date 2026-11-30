-- Prove2me | Theorems.hex_8e.hex_42.Thm_ColomboGeneralK2_pfFour_pullback_det_list
-- name    : ColomboGeneralK2.pfFour_pullback_det_list
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:54.400398+00:00
-- url     : https://prove2.me/theorems/8e426159-128a-4f02-a3f9-e0eda3fe598b
-- title:
--   Colombo General K2: pf Four pullback det list
-- statement:
--   `AD-MS` with the right-hand side expressed as genuine matrix determinants.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ADPf.lean#L221-L224
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ADPf.lean#L221-L224

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
variable {I : Type*}

theorem ColomboGeneralK2.pfFour_pullback_det_list (Z : I → Fin 4 → Fin 2 → R) (w : I → R)
    (ts : List I) :
    pfFour (pullbackList Z w ts) = pairDetSum Z w ts := by sorry
