-- Prove2me | Theorems.hex_8b.hex_20.Thm_GlobalTheory_LatChange_tagDR_whom
-- name    : GlobalTheory.LatChange.tagDR_whom
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:45:41.695701+00:00
-- url     : https://prove2.me/theorems/8b20b45b-fdac-56f6-b4a0-1ad98d8c2483
-- title:
--   Lat Change: tag DR whom
-- statement:
--   The Lat Change construction uses the tag DR whom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreePrimeRemoval.lean#L19-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreePrimeRemoval.lean#L19-L30

import Mathlib
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_83.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShiftFunctionalDecompositionStatement
import Definitions.hex_4c.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDegreePrimeRemoval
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
open GlobalTheory GlobalTheory.LatChange

theorem GlobalTheory.LatChange.tagDR_whom (Tau : Type) [Fintype Tau] (N m : ℕ) (Q : MvPolynomial (Rt Tau N) ℝ) (h : Q.IsHomogeneous m) :
    (tagDR Tau N Q).IsWeightedHomogeneous (LatticeTransfer.wt Tau N) m := by sorry
