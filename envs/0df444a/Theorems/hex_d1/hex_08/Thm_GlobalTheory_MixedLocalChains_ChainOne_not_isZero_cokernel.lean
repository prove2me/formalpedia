-- Prove2me | Theorems.hex_d1.hex_08.Thm_GlobalTheory_MixedLocalChains_ChainOne_not_isZero_cokernel
-- name    : GlobalTheory.MixedLocalChains.ChainOne.not_isZero_cokernel
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:44:09.498944+00:00
-- url     : https://prove2.me/theorems/d1080e57-afeb-5203-98af-b053f5cdc34c
-- title:
--   Chain One: not is Zero cokernel
-- statement:
--   The Chain One construction uses the not is Zero cokernel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLengthOneChainIdentityEmbedding.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLengthOneChainIdentityEmbedding.lean#L36-L46

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_b9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFrobCokernelSmulHomPow
import Definitions.hex_90.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLengthOneChainIdentityEmbedding
import Theorems.hex_51.hex_01.Thm_Formalism_MainNotions_LocalQuadraticParts_ClosedAbsoluteShare_const
import Theorems.hex_1a.hex_71.Thm_GlobalTheory_AbelianExp_HolOn_const
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_1f.hex_69.Thm_GlobalTheory_BddArc_AbsSumAt_const
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_05.hex_ad.Thm_GlobalTheory_RelExp_HolAt_const
import Theorems.hex_d2.hex_60.Thm_GlobalTheory_ThetaCompare_Reg_const
import Theorems.hex_4c.hex_b6.Thm_GlobalTheory_ZH_FrameNorm_Reg_const
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_c0.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Ck_const
import Theorems.hex_74.hex_e9.Thm_ReciprocityTheory_L2DbarEstimates_Holo_const
import Theorems.hex_47.hex_3d.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_const
import Theorems.hex_d0.hex_14.Thm_ReciprocityTheory_PGsh_Up_MulStable_const

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open GlobalTheory GlobalTheory.Vert GlobalTheory.MixedLocalChains
open GlobalTheory GlobalTheory.MixedLocalChains GlobalTheory.MixedLocalChains.ChainOne
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

theorem GlobalTheory.MixedLocalChains.ChainOne.not_isZero_cokernel {a : O} (hu : ¬ IsUnit a) :
    ¬ IsZero (cokernel (smulHom (sO O) ((Model.base O).const a))) := by sorry
