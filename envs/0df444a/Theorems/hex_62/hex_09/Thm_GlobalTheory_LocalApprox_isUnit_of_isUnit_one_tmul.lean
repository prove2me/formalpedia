-- Prove2me | Theorems.hex_62.hex_09.Thm_GlobalTheory_LocalApprox_isUnit_of_isUnit_one_tmul
-- name    : GlobalTheory.LocalApprox.isUnit_of_isUnit_one_tmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:01:37.075954+00:00
-- url     : https://prove2.me/theorems/62096b86-1126-451a-902a-393305d9642a
-- title:
--   Local Approx: is Unit of is Unit one tmul
-- statement:
--   The Local Approx construction uses the is Unit of is Unit one tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalNormApproxOfLocalPadicNorm.lean#L9-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsGlobalNormApproxOfLocalPadicNorm.lean#L9-L22

import Mathlib
import Definitions.hex_42.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoprimeMulIsIntegralOfPadicIntegralStatement
import Definitions.hex_00.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvOneAddPrimeMulPadicStatement
import Definitions.hex_89.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsApproxUnitPadicTensorStatement
import Definitions.hex_64.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalNormApproxOfLocalPadicNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LocalApprox

theorem GlobalTheory.LocalApprox.isUnit_of_isUnit_one_tmul (E : Type) [CommRing E] [Algebra ℚ E] [FiniteDimensional ℚ E]
    (ℓ : ℕ) [Fact ℓ.Prime] (b : E) (hb : IsUnit ((1 : ℚ_[ℓ]) ⊗ₜ[ℚ] b)) : IsUnit b := by sorry
