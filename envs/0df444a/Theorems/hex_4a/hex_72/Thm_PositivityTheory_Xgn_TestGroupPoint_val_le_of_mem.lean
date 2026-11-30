-- Prove2me | Theorems.hex_4a.hex_72.Thm_PositivityTheory_Xgn_TestGroupPoint_val_le_of_mem
-- name    : PositivityTheory.Xgn.TestGroupPoint.val_le_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:27:57.885661+00:00
-- url     : https://prove2.me/theorems/4a720c2f-0729-511c-b238-ac4eda27e2ba
-- title:
--   Test Group Point: val le of mem
-- statement:
--   The Test Group Point construction uses the val le of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValLeOfMem.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValLeOfMem.lean#L25-L28

import Mathlib
import Definitions.hex_61.hex_89.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_MulMemPInt
import Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR PositivityTheory.HtPt.Ra
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TestGroupPoint
variable {p : ℕ} [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal}
  {R : Type} [CommRing R] [Algebra R C] {I : Type} [Fintype I] [DecidableEq I]
omit [IsAlgClosed C] [CharZero C] [Fact p.Prime]

theorem PositivityTheory.Xgn.TestGroupPoint.val_le_of_mem (hv : v.Integers R) {r : R} (hr : r ∈ Ideal.span {(p : R)}) :
    v (algebraMap R C r) ≤ v (p : C) := by sorry
