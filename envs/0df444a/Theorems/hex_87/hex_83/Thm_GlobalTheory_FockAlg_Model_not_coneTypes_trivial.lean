-- Prove2me | Theorems.hex_87.hex_83.Thm_GlobalTheory_FockAlg_Model_not_coneTypes_trivial
-- name    : GlobalTheory.FockAlg.Model.not_coneTypes_trivial
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:29:51.048472+00:00
-- url     : https://prove2.me/theorems/87831c7a-09a9-59a0-b837-1773e477fa7a
-- title:
--   Model: not cone Types trivial
-- statement:
--   The Model construction uses the not cone Types trivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L130-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/HarmonicAllOfCompact.lean#L130-L144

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

theorem GlobalTheory.FockAlg.Model.not_coneTypes_trivial : ¬ ConeTypes (charMod 1 1 0) lamHalf := by sorry
