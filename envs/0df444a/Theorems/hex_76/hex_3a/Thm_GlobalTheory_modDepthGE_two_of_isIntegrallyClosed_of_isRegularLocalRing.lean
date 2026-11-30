-- Prove2me | Theorems.hex_76.hex_3a.Thm_GlobalTheory_modDepthGE_two_of_isIntegrallyClosed_of_isRegularLocalRing
-- name    : GlobalTheory.modDepthGE_two_of_isIntegrallyClosed_of_isRegularLocalRing
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T18:46:04.532538+00:00
-- url     : https://prove2.me/theorems/763a650d-8278-536d-aece-07e55df171c1
-- title:
--   Global Theory: mod Depth GE two of is Integrally Closed of is Regular Local Ring
-- statement:
--   The Global Theory construction uses the mod Depth GE two of is Integrally Closed of is Regular Local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGETwoOfIsIntegrallyClosedOfIsRegularLoca.lean#L35-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModDepthGETwoOfIsIntegrallyClosedOfIsRegularLoca.lean#L35-L118

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_9c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PurityFree
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_33.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RegularLocalRingNormalDomain
import Definitions.hex_4e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModDepthGETwoOfIsIntegrallyClosedOfIsRegularLoca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory
open Pointwise

theorem GlobalTheory.modDepthGE_two_of_isIntegrallyClosed_of_isRegularLocalRing :
    ∀ (R A : Type) [CommRing R] [IsRegularLocalRing R] [CommRing A] [IsDomain A]
      [IsIntegrallyClosed A] [Algebra R A] [Module.Finite R A] [FaithfulSMul R A],
      2 ≤ ringKrullDim R → ReciprocityTheory.CA.ModDepthGE R A 2 := by sorry
