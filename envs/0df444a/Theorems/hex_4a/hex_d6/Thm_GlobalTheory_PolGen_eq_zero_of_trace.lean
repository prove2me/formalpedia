-- Prove2me | Theorems.hex_4a.hex_d6.Thm_GlobalTheory_PolGen_eq_zero_of_trace
-- name    : GlobalTheory.PolGen.eq_zero_of_trace
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T01:40:53.902384+00:00
-- url     : https://prove2.me/theorems/4ad61c97-3d80-5177-bd72-cf7a09b9ffc7
-- title:
--   Pol Gen: eq zero of trace
-- statement:
--   The Pol Gen construction uses the eq zero of trace property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmHermitianTraceFormIntegral.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmHermitianTraceFormIntegral.lean#L10-L22

import Mathlib
import Definitions.hex_85.hex_1a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsHolFormConst_58064b724eb41eb4
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_21.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHermitianTraceFormIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.RealMult
open GlobalTheory GlobalTheory.PolGen
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.PolGen.eq_zero_of_trace {F : Type} [Field F] [NumberField F] (D : F)
    (h : ∀ a : 𝓞 F, Algebra.trace ℚ F ((a : F) * D) = 0) : D = 0 := by sorry
