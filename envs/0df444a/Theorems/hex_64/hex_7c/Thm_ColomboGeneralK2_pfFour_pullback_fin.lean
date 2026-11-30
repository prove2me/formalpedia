-- Prove2me | Theorems.hex_64.hex_7c.Thm_ColomboGeneralK2_pfFour_pullback_fin
-- name    : ColomboGeneralK2.pfFour_pullback_fin
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:17:04.993555+00:00
-- url     : https://prove2.me/theorems/647c8531-0b55-5f6e-8943-6f232e73f8a8
-- title:
--   Colombo General K2: pf Four pullback fin
-- statement:
--   `AD-MS` for an arbitrary number `s` of anti-diagonal column pairs.
--
--   Source: https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ADPf.lean#L227-L231
-- source:
--   https://github.com/hkjtsgmc79-boop/colombo-odd-lean/blob/250ff20a0c2edae8f37e5733b439bf9128a877bd/ColomboGeneralK2/ADPf.lean#L227-L231

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Definitions.hex_70.hex_75.Def_ColomboGeneralK2_ADPf
set_option autoImplicit true
open ColomboGeneralK2
variable {R : Type*} [CommRing R]
variable {I : Type*}

theorem ColomboGeneralK2.pfFour_pullback_fin {s : Nat} (Z : Fin s → Fin 4 → Fin 2 → R)
    (w : Fin s → R) :
    pfFour (pullbackList Z w (List.ofFn fun t ↦ t)) =
      pairDetSum Z w (List.ofFn fun t ↦ t) := by sorry
