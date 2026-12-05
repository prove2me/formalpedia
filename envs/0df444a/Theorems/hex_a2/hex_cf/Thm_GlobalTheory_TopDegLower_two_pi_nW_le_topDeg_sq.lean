-- Prove2me | Theorems.hex_a2.hex_cf.Thm_GlobalTheory_TopDegLower_two_pi_nW_le_topDeg_sq
-- name    : GlobalTheory.TopDegLower.two_pi_nW_le_topDeg_sq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T11:46:02.896562+00:00
-- url     : https://prove2.me/theorems/a2cfcf17-0768-5d0e-baf4-cbc67f14212d
-- title:
--   Top Deg Lower: two pi n W le top Deg sq
-- statement:
--   The Top Deg Lower construction uses the two pi n W le top Deg sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoPiMulWeightLengthLeMaxWeightDegreeSq.lean#L49-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwoPiMulWeightLengthLeMaxWeightDegreeSq.lean#L49-L67

import Mathlib
import Definitions.hex_a6.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeLeScaleOfPowBound
import Definitions.hex_fc.hex_be.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_OrientationExclusive
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
import Definitions.hex_24.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoPiMulWeightLengthLeMaxWeightDegreeSq
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj
open GlobalTheory GlobalTheory.TopDegLower
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L}

theorem GlobalTheory.TopDegLower.two_pi_nW_le_topDeg_sq : ∀ (D : D7) (L : SizeData₂ D) (Pm : ParameterChoice' D L) (Tp : ParamsT D L Pm) (hK : DV.KapDef D),
    2 * Real.pi * (Tp.nWn : ℝ) ≤ (GlobalTheory.IndexAssembly.topDeg Tp hK : ℝ) ^ 2 := by sorry
