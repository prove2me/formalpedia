-- Prove2me | Theorems.hex_79.hex_f6.Thm_GlobalTheory_LeviChern_levi_const_add
-- name    : GlobalTheory.LeviChern.levi_const_add
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:44:11.324998+00:00
-- url     : https://prove2.me/theorems/79f6be32-4995-4e3d-9aa6-b20d81a221ce
-- title:
--   Levi Chern: levi const add
-- statement:
--   The Levi Chern construction uses the levi const add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcBoundaryPotentialEqForm.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DdcBoundaryPotentialEqForm.lean#L10-L14

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_e3.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialSmoothInChart
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_56.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcBoundaryPotentialEqForm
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
open GlobalTheory GlobalTheory.LeviChern

theorem GlobalTheory.LeviChern.levi_const_add {ι : Type} [Fintype ι] (c : ℝ) (f : (ι → ℂ) → ℝ) (z w : ι → ℂ) :
    levi (fun x => c + f x) z w = levi f z w := by sorry
