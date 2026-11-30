-- Prove2me | Theorems.hex_85.hex_96.Thm_GlobalTheory_Mean4_two_le_weight_threshold
-- name    : GlobalTheory.Mean4.two_le_weight_threshold
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T00:46:24.415542+00:00
-- url     : https://prove2.me/theorems/8596468a-6bad-5d11-b822-2ba4f86c7307
-- title:
--   Mean4: two le weight threshold
-- statement:
--   The Mean4 construction uses the two le weight threshold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqualVolumeAndSlopeMean.lean#L14-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqualVolumeAndSlopeMean.lean#L14-L30

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_69.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeMeanOfSlopesMean
import Definitions.hex_29.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfIntersectionLimitAtZeroStatement
import Definitions.hex_d3.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqualVolumeAndSlopeMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
noncomputable section
open GlobalTheory GlobalTheory.Mean4

theorem GlobalTheory.Mean4.two_le_weight_threshold {D : D7} (Y : ShimX D.what₂.Tau) (hf : 2 < D.R.f * (Y.N - 1)) {u : Wt Y} {g : ℝ}
    (hu : WeightHyp Y u g) : 2 ≤ bigB0 Y u g := by sorry
