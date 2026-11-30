-- Prove2me | Theorems.hex_d7.hex_75.Thm_GlobalTheory_CentralizerMapTensor_commute_cenMap
-- name    : GlobalTheory.CentralizerMapTensor.commute_cenMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:30.125562+00:00
-- url     : https://prove2.me/theorems/d7754c6a-514d-5bd1-8325-a38c5f000f18
-- title:
--   Centralizer Map Tensor: commute cen Map
-- statement:
--   The Centralizer Map Tensor construction uses the commute cen Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CenMapTmulEq.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CenMapTmulEq.lean#L11-L25

import Definitions.hex_a3.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentreCompat
import Definitions.hex_ef.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenMapTmulEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CentralizerMapTensor

theorem GlobalTheory.CentralizerMapTensor.commute_cenMap (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (F B : Type) [Field F] [NumberField F] [Ring B]
    [Algebra F B] [Algebra ℚ B] [IsScalarTower ℚ F B] (a : ℚ_[ℓ] ⊗[ℚ] F) (y : ℚ_[ℓ] ⊗[ℚ] B) :
    Commute (GlobalTheory.LKInvGood.cenMap ℓ F B a) y := by sorry
