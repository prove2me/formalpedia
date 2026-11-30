-- Prove2me | Theorems.hex_a3.hex_2a.Thm_GlobalTheory_CentralizerMapTensor_cenMap_tmul_eq
-- name    : GlobalTheory.CentralizerMapTensor.cenMap_tmul_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T20:26:41.774723+00:00
-- url     : https://prove2.me/theorems/a32acf95-0ef0-4e51-a474-53290d18e94e
-- title:
--   Centralizer Map Tensor: cen Map tmul eq
-- statement:
--   The Centralizer Map Tensor construction uses the cen Map tmul eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CenMapTmulEq.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CenMapTmulEq.lean#L7-L9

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

theorem GlobalTheory.CentralizerMapTensor.cenMap_tmul_eq (ℓ : ℕ) [Fact (Nat.Prime ℓ)] (F B : Type) [Field F] [NumberField F] [Ring B]
    [Algebra F B] [Algebra ℚ B] [IsScalarTower ℚ F B] (x : ℚ_[ℓ]) (f : F) :
    GlobalTheory.LKInvGood.cenMap ℓ F B (x ⊗ₜ[ℚ] f) = x ⊗ₜ[ℚ] algebraMap F B f := by sorry
