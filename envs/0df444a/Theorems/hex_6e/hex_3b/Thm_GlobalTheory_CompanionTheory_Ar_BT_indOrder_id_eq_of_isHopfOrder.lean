-- Prove2me | Theorems.hex_6e.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_BT_indOrder_id_eq_of_isHopfOrder
-- name    : GlobalTheory.CompanionTheory.Ar.BT.indOrder_id_eq_of_isHopfOrder
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T09:25:31.498008+00:00
-- url     : https://prove2.me/theorems/6e3bf942-b3ef-502e-ab5d-15553515175d
-- title:
--   BT: ind Order id eq of is Hopf Order
-- statement:
--   The BT construction uses the ind Order id eq of is Hopf Order property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderInductionId.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderInductionId.lean#L8-L9

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_81.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExtTensor
import Definitions.hex_3e.hex_20.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderInductionId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT

theorem GlobalTheory.CompanionTheory.Ar.BT.indOrder_id_eq_of_isHopfOrder : ∀ (R : Type) [CommRing R] (T : Type) [CommGroup T] (A : Subalgebra R (T → R)), IsHopfOrder A → indOrder (MonoidHom.id T) A = A := by sorry
