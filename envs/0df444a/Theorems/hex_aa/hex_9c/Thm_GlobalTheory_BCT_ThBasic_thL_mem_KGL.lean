-- Prove2me | Theorems.hex_aa.hex_9c.Thm_GlobalTheory_BCT_ThBasic_thL_mem_KGL
-- name    : GlobalTheory.BCT.ThBasic.thL_mem_KGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:55:12.805567+00:00
-- url     : https://prove2.me/theorems/aa9c7342-e208-58de-a6e6-f7c5e2061fb8
-- title:
--   Th Basic: th L mem KGL
-- statement:
--   The Th Basic construction uses the th L mem KGL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalTwistContinuousInvolutionIntegralProperties.lean#L30-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalTwistContinuousInvolutionIntegralProperties.lean#L30-L38

import Mathlib
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_48.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaceConjugationPropertiesCmFieldStatement
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical TensorProduct
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.ThBasic
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.BCT.ThBasic.thL_mem_KGL (hU : Unr E) (n : ℕ) (w : Pl E) (k : GLw n w) (hk : k ∈ GlobalTheory.LFun.KGL w n) :
    thL n w k ∈ GlobalTheory.LFun.KGL w n := by sorry
