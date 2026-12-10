-- Prove2me | Theorems.hex_9a.hex_50.Thm_GlobalTheory_SlopeDesc_le_volSlope_of_shift
-- name    : GlobalTheory.SlopeDesc.le_volSlope_of_shift
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T13:06:55.682732+00:00
-- url     : https://prove2.me/theorems/9a5062c5-b303-5162-bb1b-dc0fd0653fef
-- title:
--   Slope Desc: le vol Slope of shift
-- statement:
--   The Slope Desc construction uses the le vol Slope of shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfAlgClosed.lean#L69-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfAlgClosed.lean#L69-L80

import Mathlib
import Definitions.hex_42.hex_eb.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SectionBaseChangeOfBasis
import Definitions.hex_bb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_IoOverLeftUnique
import Definitions.hex_7d.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TestValueEqConstMulReadingSecZ
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_b7.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemSuppOnIffIdemMulOfNatural
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FlagComponentFramedPointFrame
import Definitions.hex_ed.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.SlopeDesc
open Filter
open scoped ENNReal
open GlobalTheory.CompHt

theorem GlobalTheory.SlopeDesc.le_volSlope_of_shift {δ : ℝ} {vol vol' : ℝ → ℝ≥0∞} (h : ∀ t ε : ℝ, 0 < ε → vol' t ≤ vol (t + ε)) {s : ℝ}
    (hs : (s : EReal) ≤ volSlope δ vol') : (s : EReal) ≤ volSlope δ vol := by sorry
