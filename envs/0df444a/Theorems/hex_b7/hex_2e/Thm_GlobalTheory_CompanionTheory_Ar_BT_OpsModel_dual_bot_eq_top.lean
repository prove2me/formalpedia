-- Prove2me | Theorems.hex_b7.hex_2e.Thm_GlobalTheory_CompanionTheory_Ar_BT_OpsModel_dual_bot_eq_top
-- name    : GlobalTheory.CompanionTheory.Ar.BT.OpsModel.dual_bot_eq_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:12:03.352994+00:00
-- url     : https://prove2.me/theorems/b72e927e-37bf-55ca-924a-57dcfa926b7d
-- title:
--   Ops Model: dual bot eq top
-- statement:
--   The Ops Model construction uses the dual bot eq top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/DualTopTwoNeTop.lean#L137-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/DualTopTwoNeTop.lean#L137-L147

import Mathlib
import Definitions.hex_ce.hex_26.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualOrder
import Definitions.hex_31.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_DualTopTwoNeTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.OpsModel
open GlobalTheory.CompanionTheory.Ar.BT
variable {R : Type} [CommRing R] {T H : Type} [CommGroup T] [CommGroup H]

theorem GlobalTheory.CompanionTheory.Ar.BT.OpsModel.dual_bot_eq_top : dualOrder (⊥ : Subalgebra R (T → R)) = ⊤ := by sorry
