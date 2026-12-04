-- Prove2me | Theorems.hex_c9.hex_48.Thm_GlobalTheory_BrCompare_rowDiv_succ_rec
-- name    : GlobalTheory.BrCompare.rowDiv_succ_rec
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:37:12.937337+00:00
-- url     : https://prove2.me/theorems/c948687b-9dff-5829-b16f-cf54e4a690b4
-- title:
--   Br Compare: row Div succ rec
-- statement:
--   The Br Compare construction uses the row Div succ rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLeOfHighestVectorRowOperatorStable.lean#L10-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLeOfHighestVectorRowOperatorStable.lean#L10-L59

import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_7a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylLeOfHighestVectorRowOperatorStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck GlobalTheory.BrCompare
open GlobalTheory GlobalTheory.BrCompare

theorem GlobalTheory.BrCompare.rowDiv_succ_rec (R : Type) [CommRing R] {r m : ℕ} (a b : Fin r) (f : MvPolynomial (Fin r × Fin m) R) (k : ℕ) :
    ((k : MvPolynomial (Fin r × Fin m) R) + 1) * rowDiv R a b (k + 1) f +
      (if a = b then 1 else 0) * (k : MvPolynomial (Fin r × Fin m) R) * rowDiv R a b k f =
      rowE R r m a b (rowDiv R a b k f) := by sorry
