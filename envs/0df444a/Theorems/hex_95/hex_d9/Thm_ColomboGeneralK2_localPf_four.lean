-- Prove2me | Theorems.hex_95.hex_d9.Thm_ColomboGeneralK2_localPf_four
-- name    : ColomboGeneralK2.localPf_four
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:16:29.318682+00:00
-- url     : https://prove2.me/theorems/95d9852f-e98b-54bb-adc6-b8b5c5ebae4f
-- title:
--   Colombo General K2: local Pf four
-- statement:
--   The recursive definition specializes to the standard four-by-four formula.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ADPf.lean#L38-L48
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ADPf.lean#L38-L48

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]

theorem ColomboGeneralK2.localPf_four (A : Fin 4 → Fin 4 → R) :
    localPf A [0, 1, 2, 3] = pfFour A := by sorry
