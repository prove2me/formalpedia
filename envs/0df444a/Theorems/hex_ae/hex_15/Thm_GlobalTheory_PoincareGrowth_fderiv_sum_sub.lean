-- Prove2me | Theorems.hex_ae.hex_15.Thm_GlobalTheory_PoincareGrowth_fderiv_sum_sub
-- name    : GlobalTheory.PoincareGrowth.fderiv_sum_sub
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:10:16.571288+00:00
-- url     : https://prove2.me/theorems/ae152fa8-cc46-5b1b-8862-06920bbe103b
-- title:
--   Poincare Growth: fderiv sum sub
-- statement:
--   The Poincare Growth construction uses the fderiv sum sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareFormTwoSidedBound.lean#L12-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareFormTwoSidedBound.lean#L12-L17

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_6d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormulaStatement
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_d9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormTwoSidedBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.PoincareGrowth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem GlobalTheory.PoincareGrowth.fderiv_sum_sub {ι : Type} [Fintype ι] (g : ι → E → ℝ) (a : ℝ) (z : E)
    (hg : ∀ i, DifferentiableAt ℝ (g i) z) :
    fderiv ℝ (fun y => ∑ i, g i y - a) z = ∑ i, fderiv ℝ (g i) z := by sorry
