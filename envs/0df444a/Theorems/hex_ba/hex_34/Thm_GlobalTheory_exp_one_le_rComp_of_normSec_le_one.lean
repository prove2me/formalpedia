-- Prove2me | Theorems.hex_ba.hex_34.Thm_GlobalTheory_exp_one_le_rComp_of_normSec_le_one
-- name    : GlobalTheory.exp_one_le_rComp_of_normSec_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:27:21.841494+00:00
-- url     : https://prove2.me/theorems/ba34112e-ba0a-4139-971d-8d321e127715
-- title:
--   Global Theory: exp one le r Comp of norm Sec le one
-- statement:
--   The Global Theory construction uses the exp one le r Comp of norm Sec le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareFormBoundOfDdc.lean#L12-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincareFormBoundOfDdc.lean#L12-L19

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_6d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormulaStatement
import Definitions.hex_10.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothInChartStatement
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_21.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormBoundOfDdc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory
open scoped ContDiff
open GlobalTheory

theorem GlobalTheory.exp_one_le_rComp_of_normSec_le_one {X : Type} [TopologicalSpace X] {m : ℕ}
    (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (i : Fin m) (y : X)
    (h : normSec (L i) (s i) y ≤ 1) : Real.exp 1 ≤ rComp L s i y := by sorry
