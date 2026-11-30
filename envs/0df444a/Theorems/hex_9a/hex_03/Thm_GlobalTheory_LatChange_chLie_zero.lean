-- Prove2me | Theorems.hex_9a.hex_03.Thm_GlobalTheory_LatChange_chLie_zero
-- name    : GlobalTheory.LatChange.chLie_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:44:06.80094+00:00
-- url     : https://prove2.me/theorems/9a03c394-f26e-50e7-aab0-bd81f7029fc8
-- title:
--   Lat Change: ch Lie zero
-- statement:
--   The Lat Change construction uses the ch Lie zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreePrimeRemoval.lean#L47-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArithmeticDegreePrimeRemoval.lean#L47-L61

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

theorem GlobalTheory.LatChange.chLie_zero {D : D7} (N j : ℕ) (hj : j ≤ N) (σ : EmbC D) :
    chLie (D := D) (N := N) j 0 σ = C (σ.elim (fun _ => (j : ℝ)) (fun _ => (N : ℝ) - j)) := by sorry
