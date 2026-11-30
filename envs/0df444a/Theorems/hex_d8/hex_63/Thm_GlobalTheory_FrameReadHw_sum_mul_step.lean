-- Prove2me | Theorems.hex_d8.hex_63.Thm_GlobalTheory_FrameReadHw_sum_mul_step
-- name    : GlobalTheory.FrameReadHw.sum_mul_step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:36:00.362722+00:00
-- url     : https://prove2.me/theorems/d8631dd4-f884-54e4-93dd-6e503c6b114d
-- title:
--   Frame Read Hw: sum mul step
-- statement:
--   The Frame Read Hw construction uses the sum mul step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FrameReadingLeadingMinorProductExtremal.lean#L99-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CuspFormEvaluations/FrameReadingLeadingMinorProductExtremal.lean#L99-L107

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
variable {R : Type} [CommRing R]

theorem GlobalTheory.FrameReadHw.sum_mul_step (B : ℕ → ℕ) (hB : Antitone B) (m : ℕ) :
    ∑ i ∈ Finset.range m, i * (B i - B (i + 1)) + B 0 + m * B m = ∑ i ∈ Finset.range (m + 1), B i := by sorry
