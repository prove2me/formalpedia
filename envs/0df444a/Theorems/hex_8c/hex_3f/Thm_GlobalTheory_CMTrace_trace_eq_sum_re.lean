-- Prove2me | Theorems.hex_8c.hex_3f.Thm_GlobalTheory_CMTrace_trace_eq_sum_re
-- name    : GlobalTheory.CMTrace.trace_eq_sum_re
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:01:48.289043+00:00
-- url     : https://prove2.me/theorems/8c3f3354-b761-51e6-94fa-bc54ce27edeb
-- title:
--   CMTrace: trace eq sum re
-- statement:
--   The CMTrace construction uses the trace eq sum re property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTraceFormImaginaryPart.lean#L48-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CmTraceFormImaginaryPart.lean#L48-L62

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_c0.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PolarisationModuleIndex
import Definitions.hex_03.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmTraceFormImaginaryPart
import Theorems.hex_1e.hex_d3.Thm_GlobalTheory_PeriodOnto_trace_eq_sum_re
import Theorems.hex_c1.hex_35.Thm_GlobalTheory_UnitFrame_trace_eq_sum_re
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CMVal GlobalTheory.LatJet GlobalTheory.RealMult
open GlobalTheory.IndefiniteRowSideFullHecke.PolarisationModuleIndex (latMod polMod dualLat TrInt bar)
open GlobalTheory GlobalTheory.CMTrace

theorem GlobalTheory.CMTrace.trace_eq_sum_re {E : Type} [Field E] [NumberField E] [IsCMField E] {I : Type} [Fintype I]
    (φ : I → E →+* ℂ) (hφ : IsCMType φ) (w : E) :
    ((Algebra.trace ℚ E w : ℚ) : ℝ) = ∑ i, 2 * (φ i w).re := by sorry
