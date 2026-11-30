-- Prove2me | Theorems.hex_d1.hex_88.Thm_GlobalTheory_CompanionTheory_Ar_BT_OpsModel_dual_top_le_mu
-- name    : GlobalTheory.CompanionTheory.Ar.BT.OpsModel.dual_top_le_mu
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T09:22:38.799641+00:00
-- url     : https://prove2.me/theorems/d1888e6b-d66a-5465-8cab-7ef8a47cb223
-- title:
--   Ops Model: dual top le mu
-- statement:
--   The Ops Model construction uses the dual top le mu property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/DualTopTwoNeTop.lean#L51-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/CommutativeAlgebra/DualTopTwoNeTop.lean#L51-L67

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

theorem GlobalTheory.CompanionTheory.Ar.BT.OpsModel.dual_top_le_mu [Finite T] : dualOrder (⊤ : Subalgebra R (T → R)) ≤ muOrder R (T →* Rˣ) := by sorry
