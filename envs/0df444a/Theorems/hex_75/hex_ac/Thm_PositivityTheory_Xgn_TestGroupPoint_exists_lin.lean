-- Prove2me | Theorems.hex_75.hex_ac.Thm_PositivityTheory_Xgn_TestGroupPoint_exists_lin
-- name    : PositivityTheory.Xgn.TestGroupPoint.exists_lin
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:58:23.554002+00:00
-- url     : https://prove2.me/theorems/75ac4b68-6aeb-5532-a80f-a5832f3c564c
-- title:
--   Test Group Point: exists lin
-- statement:
--   The Test Group Point construction uses the exists lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValLeOfMem.lean#L31-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValLeOfMem.lean#L31-L39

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
omit [IsAlgClosed C] [CharZero C]

theorem PositivityTheory.Xgn.TestGroupPoint.exists_lin {M : Submodule R ((I → ZMod p) → C)} (hM : M ≤ intFun R _) {f : (I → ZMod p) → C}
    (hf : f ∈ afFun p M) : ∃ l : I → R, ∀ x, f x - algebraMap R C (∑ i, l i * ((x i).val : R)) ∈ pInt (C := C) R p := by sorry
