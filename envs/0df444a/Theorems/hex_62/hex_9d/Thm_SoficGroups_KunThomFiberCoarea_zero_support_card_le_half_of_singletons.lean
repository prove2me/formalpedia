-- Prove2me | Theorems.hex_62.hex_9d.Thm_SoficGroups_KunThomFiberCoarea_zero_support_card_le_half_of_singletons
-- name    : SoficGroups.KunThomFiberCoarea.zero_support_card_le_half_of_singletons
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:23.501339+00:00
-- url     : https://prove2.me/theorems/629dc5a9-badf-4762-8c02-20a50823c70d
-- title:
--   SoficGroups.KunThomFiberCoarea.zero_support_card_le_half_of_singletons
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.KunThomFiberCoarea

theorem SoficGroups.KunThomFiberCoarea.zero_support_card_le_half_of_singletons
    {V : Type*} [Fintype V] [DecidableEq V]
    (f : V → ℕ)
    (hsingle : Fintype.card V ≤ 2 * (singletonSupport f).card) :
    2 * (positiveNatSupport
      (fun x => if f x = 0 then 1 else 0)).card ≤
        Fintype.card V := by sorry
