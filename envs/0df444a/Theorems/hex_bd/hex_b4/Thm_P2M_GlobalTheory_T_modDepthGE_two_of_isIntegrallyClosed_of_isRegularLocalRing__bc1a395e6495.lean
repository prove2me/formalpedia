-- Prove2me | Theorems.hex_bd.hex_b4.Thm_P2M_GlobalTheory_T_modDepthGE_two_of_isIntegrallyClosed_of_isRegularLocalRing__bc1a395e6495
-- name    : P2M_GlobalTheory_T_modDepthGE_two_of_isIntegrallyClosed_of_isRegularLocalRing__bc1a395e6495
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T18:48:05.633134+00:00
-- url     : https://prove2.me/theorems/bdb4f826-ad49-563f-ae42-4deab7aecb6c
-- title:
--   P2 M Global Theory T mod Depth GE two of is Integrally Closed of is Regular Local Ring  bc1a395e6495: P2 M Global Theory T mod Depth GE two of is Integrally Closed of is Regular Local Ring  bc1a395e64
-- statement:
--   The P2 M Global Theory T mod Depth GE two of is Integrally Closed of is Regular Local Ring  bc1a395e6495 construction uses the P2 M Global Theory T mod Depth GE two of is Integrally Closed of is Regular Local Ring  bc1a395e6495 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGETwoOfIsIntegrallyClosedOfIsRegularLocaStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGETwoOfIsIntegrallyClosedOfIsRegularLocaStatement.lean#L8-L9

import Mathlib
import Definitions.hex_4e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoOfIsIntegrallyClosedOfIsRegularLoca
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFree
import Definitions.hex_52.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoOfIsIntegrallyClosedOfIsRegularLocaStatement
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

theorem P2M_GlobalTheory_T_modDepthGE_two_of_isIntegrallyClosed_of_isRegularLocalRing__bc1a395e6495 : ∀ (R A : Type) [CommRing R] [IsRegularLocalRing R] [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [Algebra R A] [Module.Finite R A] [FaithfulSMul R A], 2 ≤ ringKrullDim R → ReciprocityTheory.CA.ModDepthGE R A 2 := by sorry

alias «GlobalTheory».«T».«modDepthGE_two_of_isIntegrallyClosed_of_isRegularLocalRing'» := P2M_GlobalTheory_T_modDepthGE_two_of_isIntegrallyClosed_of_isRegularLocalRing__bc1a395e6495
