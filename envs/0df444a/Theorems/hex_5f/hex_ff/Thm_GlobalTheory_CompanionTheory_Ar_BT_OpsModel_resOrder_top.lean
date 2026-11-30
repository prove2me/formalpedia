-- Prove2me | Theorems.hex_5f.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_BT_OpsModel_resOrder_top
-- name    : GlobalTheory.CompanionTheory.Ar.BT.OpsModel.resOrder_top
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T11:12:03.976409+00:00
-- url     : https://prove2.me/theorems/5fffc879-2f2b-50e4-9285-5598ec4641b0
-- title:
--   Ops Model: res Order top
-- statement:
--   The Ops Model construction uses the res Order top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/DualTopTwoNeTop.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/DualTopTwoNeTop.lean#L26-L30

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

theorem GlobalTheory.CompanionTheory.Ar.BT.OpsModel.resOrder_top (ι : H →* T) (hι : Function.Injective ι) :
    resOrder ι (⊤ : Subalgebra R (T → R)) = ⊤ := by sorry
