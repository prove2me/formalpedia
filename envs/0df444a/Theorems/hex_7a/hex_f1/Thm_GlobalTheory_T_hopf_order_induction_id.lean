-- Prove2me | Theorems.hex_7a.hex_f1.Thm_GlobalTheory_T_hopf_order_induction_id
-- name    : GlobalTheory.T.hopf_order_induction_id
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:11:47.661133+00:00
-- url     : https://prove2.me/theorems/7af182ee-7d00-54cc-bab3-afb0081f6b1f
-- title:
--   T: hopf order induction id
-- statement:
--   The T construction uses the hopf order induction id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderInductionIdStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HopfOrderInductionIdStatement.lean#L7-L8

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderInductionId
import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_af.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HopfOrderInductionIdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.BT TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.hopf_order_induction_id : ∀ (R : Type) [CommRing R] (T : Type) [CommGroup T] (A : Subalgebra R (T → R)), IsHopfOrder A → indOrder (MonoidHom.id T) A = A := by sorry
