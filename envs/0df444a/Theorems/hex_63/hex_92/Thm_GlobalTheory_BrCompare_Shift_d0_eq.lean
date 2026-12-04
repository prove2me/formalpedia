-- Prove2me | Theorems.hex_63.hex_92.Thm_GlobalTheory_BrCompare_Shift_d0_eq
-- name    : GlobalTheory.BrCompare.Shift.d0_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:37:02.550474+00:00
-- url     : https://prove2.me/theorems/63924a0e-e09a-5576-8ceb-0cd83dc9ff15
-- title:
--   Shift: d0 eq
-- statement:
--   The Shift construction uses the d0 eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BranchingListCharacterProduct.lean#L55-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BranchingListCharacterProduct.lean#L55-L60

import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_1f.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BranchingListCharacterProduct
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BranchingDeterminantCap Formalism.BasicNotions Formalism.L2.DIV GlobalTheory.Mem.Gelf GlobalTheory.Mem.GelfCheck GlobalTheory.BrCompare
open GlobalTheory GlobalTheory.BrCompare GlobalTheory.BrCompare.Shift
variable {n : ℕ} {lam : DomWeight (n + 1)} {sg : DomWeight n}

theorem GlobalTheory.BrCompare.Shift.d0_eq (hE : GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators.EqualLast lam sg) :
    Formalism.BranchingDeterminantCap.d0 (lamZ (lamN lam)) (fun i => (sg.natW i : ℤ)) = GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators.dZero lam sg := by sorry
