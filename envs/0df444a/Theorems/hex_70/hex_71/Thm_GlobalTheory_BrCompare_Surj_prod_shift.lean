-- Prove2me | Theorems.hex_70.hex_71.Thm_GlobalTheory_BrCompare_Surj_prod_shift
-- name    : GlobalTheory.BrCompare.Surj.prod_shift
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:37:11.130515+00:00
-- url     : https://prove2.me/theorems/70716b0e-b93d-5e3c-8cf6-291ecffccf51
-- title:
--   Surj: prod shift
-- statement:
--   The Surj construction uses the prod shift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylSpannedByInterlacing.lean#L59-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualWeylSpannedByInterlacing.lean#L59-L73

import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_69.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylSpannedByInterlacing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck GlobalTheory.BrCompare
noncomputable section
open GlobalTheory GlobalTheory.BrCompare GlobalTheory.BrCompare.Surj
open GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators
variable {K : Type} [Field K]

theorem GlobalTheory.BrCompare.Surj.prod_shift {A : Type} [CommMonoid A] {n : ℕ} (D : ℕ → A) (h0 : D 0 = 1) (b : Fin n → ℕ) :
    ∏ i : Fin n, D i.val ^ b i = ∏ i : Fin n, D (i.val + 1) ^ nuNext b i := by sorry
