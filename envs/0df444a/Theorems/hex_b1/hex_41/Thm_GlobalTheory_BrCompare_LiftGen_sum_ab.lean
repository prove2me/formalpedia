-- Prove2me | Theorems.hex_b1.hex_41.Thm_GlobalTheory_BrCompare_LiftGen_sum_ab
-- name    : GlobalTheory.BrCompare.LiftGen.sum_ab
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T15:03:56.84676+00:00
-- url     : https://prove2.me/theorems/b1412eb4-29dc-5372-a5a3-6d949bac24db
-- title:
--   Lift Gen: sum ab
-- statement:
--   The Lift Gen construction uses the sum ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratorsInDualWeylModule.lean#L44-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratorsInDualWeylModule.lean#L44-L54

import Mathlib
import Definitions.hex_95.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CapelliDeterminantFirstRowsMemBmW
import Definitions.hex_64.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CoefficientSpaceEqSpanOrbitExtremalVector
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_31.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratorsInDualWeylModule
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
open GlobalTheory GlobalTheory.BrCompare GlobalTheory.BrCompare.LiftGen
open GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators
variable {n : ℕ} {lam : DomWeight (n + 1)} {sg : DomWeight n}

theorem GlobalTheory.BrCompare.LiftGen.sum_ab (h : GlobalTheory.IndefiniteRowSideFullHecke.InterlacingNumerators.Interlace lam sg) (t : Fin n) :
    ((∑ i : Fin n, (aNum lam sg i * initW n (i.val + 1) t) + ∑ i : Fin n, (bNum lam sg i * initW n (i.val + 1) t) : ℕ) : ℤ)
      = lam.w t.castSucc - lam.w (Fin.last n) := by sorry
