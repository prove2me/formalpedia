-- Prove2me | Theorems.hex_cb.hex_32.Thm_P2M_GlobalTheory_T_isSMulRegular_of_etale_punctured_of_depth_pos_domain__d6102fc27c29
-- name    : P2M_GlobalTheory_T_isSMulRegular_of_etale_punctured_of_depth_pos_domain__d6102fc27c29
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T02:21:18.925929+00:00
-- url     : https://prove2.me/theorems/cb32a1ab-8c8f-4857-9806-2a23c9e43c9e
-- title:
--   P2 M Global Theory T is SMul Regular of etale punctured of depth pos domain  d6102fc27c29: P2 M Global Theory T is SMul Regular of etale punctured of depth pos domain  d6102fc27c29
-- statement:
--   The P2 M Global Theory T is SMul Regular of etale punctured of depth pos domain  d6102fc27c29 construction uses the P2 M Global Theory T is SMul Regular of etale punctured of depth pos domain  d6102fc27c29 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSMulRegularOfEtalePuncturedOfDepthPosDomainStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsSMulRegularOfEtalePuncturedOfDepthPosDomainStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfEtalePuncturedOfDepthPosDomain
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_70.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSMulRegularOfEtalePuncturedOfDepthPosDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct Pointwise
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_isSMulRegular_of_etale_punctured_of_depth_pos_domain__d6102fc27c29 : ∀ (S : Type) [CommRing S] [IsLocalRing S] [IsNoetherianRing S] [IsDomain S] (A : Type) [CommRing A] [Algebra S A], ReciprocityTheory.CA.ModDepthGE S A 1 → (∀ (p : Ideal S) [p.IsPrime], p ≠ maximalIdeal S → Algebra.Etale (Localization.AtPrime p) (TensorProduct S (Localization.AtPrime p) A)) → ∀ s : S, s ≠ 0 → IsSMulRegular A s := by sorry

alias «GlobalTheory».«T».«isSMulRegular_of_etale_punctured_of_depth_pos_domain'» := P2M_GlobalTheory_T_isSMulRegular_of_etale_punctured_of_depth_pos_domain__d6102fc27c29
