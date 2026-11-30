-- Prove2me | Theorems.hex_64.hex_3b.Thm_GlobalTheory_FockAlg_Model_not_mem_harm2
-- name    : GlobalTheory.FockAlg.Model.not_mem_harm2
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:29:58.818265+00:00
-- url     : https://prove2.me/theorems/643b4c0b-ea30-585a-885a-d28e7de45b56
-- title:
--   Model: not mem harm2
-- statement:
--   The Model construction uses the not mem harm2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L61-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L61-L74

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_b5.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HarmonicAllOfCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockAlg GlobalTheory.FockAlg.Model
open Formalism.BasicNotions.TH MvPolynomial

theorem GlobalTheory.FockAlg.Model.not_mem_harm2 :
    (X (.inl 0, .inl 0) * X (.inr 0, .inl 0) : Pol 1 1 1 0) ∉ harm2 1 1 1 0 := by sorry
