-- Prove2me | Theorems.hex_62.hex_68.Thm_GlobalTheory_PoincarePotOn_exp_one_le_rComp
-- name    : GlobalTheory.PoincarePotOn.exp_one_le_rComp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T11:14:42.98637+00:00
-- url     : https://prove2.me/theorems/62687ffb-77bc-441a-b51a-0876ee486b7e
-- title:
--   Poincare Pot On: exp one le r Comp
-- statement:
--   The Poincare Pot On construction uses the exp one le r Comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincarePotentialIsPotential.lean#L9-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PoincarePotentialIsPotential.lean#L9-L17

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_ff.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincarePotentialIsPotential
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
open GlobalTheory GlobalTheory.PoincarePotOn

theorem GlobalTheory.PoincarePotOn.exp_one_le_rComp {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) {m : ℕ}
    (L : Fin m → LocPot X) (s : Fin m → X → X → ℂ) (D : Fin m → Set X)
    (hB : IsBoundary A L s D) (i : Fin m) (y : X) : Real.exp 1 ≤ rComp L s i y := by sorry
