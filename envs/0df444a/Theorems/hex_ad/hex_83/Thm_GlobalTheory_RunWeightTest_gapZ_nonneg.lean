-- Prove2me | Theorems.hex_ad.hex_83.Thm_GlobalTheory_RunWeightTest_gapZ_nonneg
-- name    : GlobalTheory.RunWeightTest.gapZ_nonneg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T10:44:04.485576+00:00
-- url     : https://prove2.me/theorems/ad835f95-fbcb-5af7-bad3-20482fab72c1
-- title:
--   Run Weight Test: gap Z nonneg
-- statement:
--   The Run Weight Test construction uses the gap Z nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/EntriesOfGaps.lean#L13-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/EntriesOfGaps.lean#L13-L18

import Mathlib
import Definitions.hex_2c.hex_03.Def_Formalism_SharpRestriction_Divisibility_AbelianOpenPart_OEOsInjective
import Definitions.hex_03.hex_74.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_ThetaMemLattice
import Definitions.hex_93.hex_06.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_EntriesOfGaps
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
open GlobalTheory GlobalTheory.RunWeightTest
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons

theorem GlobalTheory.RunWeightTest.gapZ_nonneg {p : ℕ} {l : Fin p → ℕ} (hl : Antitone l) (i : Fin p) : 0 ≤ WeightAlgebra.gapZ l i := by sorry
