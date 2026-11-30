-- Prove2me | Theorems.hex_70.hex_61.Thm_P2M_GlobalTheory_T_isSMulRegular_of_etale_punctured_of_depth_pos__a864d99f3fa6
-- name    : P2M_GlobalTheory_T_isSMulRegular_of_etale_punctured_of_depth_pos__a864d99f3fa6
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:48:10.573599+00:00
-- url     : https://prove2.me/theorems/7061187f-dac2-4990-80e4-15e34061c786
-- title:
--   P2 M Global Theory T is SMul Regular of etale punctured of depth pos  a864d99f3fa6: P2 M Global Theory T is SMul Regular of etale punctured of depth pos  a864d99f3fa6
-- statement:
--   The P2 M Global Theory T is SMul Regular of etale punctured of depth pos  a864d99f3fa6 construction uses the P2 M Global Theory T is SMul Regular of etale punctured of depth pos  a864d99f3fa6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSMulRegularOfEtalePuncturedOfDepthPosStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSMulRegularOfEtalePuncturedOfDepthPosStatement.lean#L8-L9

import Mathlib
import Definitions.hex_6c.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfEtalePuncturedOfDepthPos
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFree
import Definitions.hex_4c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfEtalePuncturedOfDepthPosStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isSMulRegular_of_etale_punctured_of_depth_pos__a864d99f3fa6 : ∀ (R A : Type) [CommRing R] [IsRegularLocalRing R] [CommRing A] [Algebra R A] [Module.Finite R A], ReciprocityTheory.CA.ModDepthGE R A 1 → (∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R → Algebra.Etale (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) A)) → ∀ f : R, f ≠ 0 → IsSMulRegular A f := by sorry

alias «GlobalTheory».«T».«isSMulRegular_of_etale_punctured_of_depth_pos'» := P2M_GlobalTheory_T_isSMulRegular_of_etale_punctured_of_depth_pos__a864d99f3fa6
