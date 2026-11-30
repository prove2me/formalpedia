-- Prove2me | Theorems.hex_4e.hex_1b.Thm_GlobalTheory_Mean4_twelve_le_mul_sq
-- name    : GlobalTheory.Mean4.twelve_le_mul_sq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:45:40.593815+00:00
-- url     : https://prove2.me/theorems/4e1b59e3-885f-5f4d-99ed-4487b6ee0700
-- title:
--   Mean4: twelve le mul sq
-- statement:
--   The Mean4 construction uses the twelve le mul sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThresholdAndLogComparison.lean#L10-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThresholdAndLogComparison.lean#L10-L16

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_a6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThresholdAndLogComparison
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.twelve_le_mul_sq (f N : ℕ) (h : 2 < f * (N - 1)) : 12 ≤ f * N ^ 2 := by sorry
