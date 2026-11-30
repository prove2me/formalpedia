-- Prove2me | Theorems.hex_57.hex_c5.Thm_SoficGroups_KunThomFiberCoarea_secondFiber_nonSingletonSecondEdges
-- name    : SoficGroups.KunThomFiberCoarea.secondFiber_nonSingletonSecondEdges
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:24.345557+00:00
-- url     : https://prove2.me/theorems/57c5ec7d-cf9f-45c9-ba52-552448da574b
-- title:
--   SoficGroups.KunThomFiberCoarea.secondFiber_nonSingletonSecondEdges
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.KunThomFiberCoarea

theorem SoficGroups.KunThomFiberCoarea.secondFiber_nonSingletonSecondEdges
    {V : Type*} [DecidableEq V]
    (U : Finset (V × V)) (x : V) :
    secondFiber (nonSingletonSecondEdges U) x =
      if secondMultiplicity U x ≠ 1 then secondFiber U x else ∅ := by sorry
