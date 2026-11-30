-- Prove2me | Theorems.hex_bd.hex_58.Thm_P2M_GlobalTheory_FirstRows_w___le_fcf64306d897
-- name    : P2M_GlobalTheory_FirstRows_w___le_fcf64306d897
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:12:07.72692+00:00
-- url     : https://prove2.me/theorems/bd58c2ff-6647-5274-9f9b-697b1293fc32
-- title:
--   P2 M Global Theory First Rows w   le fcf64306d897: P2 M Global Theory First Rows w   le fcf64306d897
-- statement:
--   The P2 M Global Theory First Rows w   le fcf64306d897 construction uses the P2 M Global Theory First Rows w   le fcf64306d897 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FirstRowsBoundAndSizesBounds.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/FirstRowsBoundAndSizesBounds.lean#L60-L63

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_83.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmQuadraticFormEqAlternatingForm
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulRowsScaledWeightLeKappaRows
import Definitions.hex_c3.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_KappaRowsEntriesLeSizes
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CloudSizesBetweenZeroAndTwiceB
import Definitions.hex_7d.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_FirstRowsBoundAndSizesBounds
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
open GlobalTheory GlobalTheory.FirstRows
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.DIV Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.L2.FormalSeriesBounds GlobalTheory.GoodDepth GlobalTheory.RunDepth

theorem P2M_GlobalTheory_FirstRows_w___le_fcf64306d897 (s : Scale) (n : ℕ) (hn : 1 ≤ n) (hx : 3 ≤ s.x) : s.w'' n ≤ s.b' / 3 := by sorry

alias «GlobalTheory».«FirstRows».«w''_le» := P2M_GlobalTheory_FirstRows_w___le_fcf64306d897
