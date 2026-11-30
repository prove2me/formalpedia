-- Prove2me | Theorems.hex_65.hex_6f.Thm_GlobalTheory_FrameReadHw_cut_antitone
-- name    : GlobalTheory.FrameReadHw.cut_antitone
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T23:39:50.248046+00:00
-- url     : https://prove2.me/theorems/656f9436-faee-5d16-9ebd-15ca65c15a9a
-- title:
--   Frame Read Hw: cut antitone
-- statement:
--   The Frame Read Hw construction uses the cut antitone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FrameReadingLeadingMinorProductExtremal.lean#L165-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FrameReadingLeadingMinorProductExtremal.lean#L165-L169

import Mathlib
import Definitions.hex_6f.hex_95.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_LetAct
import Definitions.hex_36.hex_e2.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_TotalDegreeEqOfMemHarmA
import Definitions.hex_ec.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_FrameReadingLeadingMinorProductExtremal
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
open GlobalTheory GlobalTheory.FrameReadHw
open NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.FrameRead
open scoped Classical

theorem GlobalTheory.FrameReadHw.cut_antitone {a : ℕ → ℕ} (ha : Antitone a) (m : ℕ) : Antitone (cut a m) := by sorry
