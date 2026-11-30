-- Prove2me | Theorems.hex_7e.hex_eb.Thm_LateralTheory_DivDb_TangentFieldExtension_ev_DX
-- name    : LateralTheory.DivDb.TangentFieldExtension.ev_DX
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:48:15.347293+00:00
-- url     : https://prove2.me/theorems/7eeb9c01-a4a8-5d5c-880f-1ec61ed9e41c
-- title:
--   Tangent Field Extension: ev DX
-- statement:
--   The Tangent Field Extension construction uses the ev DX property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentFieldExtension.lean#L10-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/TangentFieldExtension.lean#L10-L25

import Definitions.hex_be.hex_f1.Def_Development_EtaleCohomology_DivisorCycles_OpenCoset
import Definitions.hex_13.hex_10.Def_Development_EtaleCohomology_DivisorCycles_TangentFieldExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.TangentFieldExtension
open LateralTheory.DivDb
variable {C : Type} [Field C] {N : ℕ}

theorem LateralTheory.DivDb.TangentFieldExtension.ev_DX (Y x : Mat C N) (f : MP C N) : ev x (DX Y f) = dAt f x (Y * x) := by sorry
