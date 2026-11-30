-- Prove2me | Theorems.hex_49.hex_8d.Thm_GlobalTheory_FockAlg_Model_coneTypes_rank_one
-- name    : GlobalTheory.FockAlg.Model.coneTypes_rank_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:30:11.194169+00:00
-- url     : https://prove2.me/theorems/498df158-44df-5eb6-855d-f77308188d48
-- title:
--   Model: cone Types rank one
-- statement:
--   The Model construction uses the cone Types rank one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L106-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L106-L122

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

theorem GlobalTheory.FockAlg.Model.coneTypes_rank_one (c d : ℚ) : ConeTypes (charMod 1 0 c) (fun _ => d) ↔ c = d := by sorry
