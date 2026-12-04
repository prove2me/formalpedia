-- Prove2me | Theorems.hex_7f.hex_0d.Thm_GlobalTheory_BrCompare_rowDiv_mem_of_rowE
-- name    : GlobalTheory.BrCompare.rowDiv_mem_of_rowE
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:37:08.723914+00:00
-- url     : https://prove2.me/theorems/7f0d97cb-88a0-5d52-b23e-5687ce7eca5e
-- title:
--   Br Compare: row Div mem of row E
-- statement:
--   The Br Compare construction uses the row Div mem of row E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLeOfHighestVectorRowOperatorStable.lean#L61-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylLeOfHighestVectorRowOperatorStable.lean#L61-L75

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

theorem GlobalTheory.BrCompare.rowDiv_mem_of_rowE {K : Type} [Field K] [CharZero K] {r m : ℕ} (a b : Fin r)
    (M : Submodule K (MvPolynomial (Fin r × Fin m) K)) (h : ∀ f ∈ M, rowE K r m a b f ∈ M) (k : ℕ)
    {f : MvPolynomial (Fin r × Fin m) K} (hf : f ∈ M) : rowDiv K a b k f ∈ M := by sorry
