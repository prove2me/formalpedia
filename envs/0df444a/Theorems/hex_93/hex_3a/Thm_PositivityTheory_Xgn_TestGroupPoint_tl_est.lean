-- Prove2me | Theorems.hex_93.hex_3a.Thm_PositivityTheory_Xgn_TestGroupPoint_tl_est
-- name    : PositivityTheory.Xgn.TestGroupPoint.tl_est
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:58:26.540748+00:00
-- url     : https://prove2.me/theorems/933a38ca-fe85-52b9-be06-2f218e7e11c1
-- title:
--   Test Group Point: tl est
-- statement:
--   The Test Group Point construction uses the tl est property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValLeOfMem.lean#L42-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TorusUniformisation/ChowMahlerFamilies/ValLeOfMem.lean#L42-L72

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
omit [IsAlgClosed C] [DecidableEq I]

theorem PositivityTheory.Xgn.TestGroupPoint.tl_est (hv : v.Integers R) (hp : v (p : C) < 1) {ζ : C} (hζ : IsPrimitiveRoot ζ p) {c : R}
    (hc : algebraMap R C c = tl p ζ) (ε : Matrix I I (ZMod p)) (Eg : Matrix I I R)
    (hE : ∀ m m', Eg m m' - ((ε m m').val : R) ∈ Ideal.span {(p : R)}) (y : I → R) (z : I → ZMod p) :
    v (∑ m, algebraMap R C (y m) * tl p (ζ ^ ((ε *ᵥ z) m).val) -
      algebraMap R C c * algebraMap R C (∑ i, (y ᵥ* Eg) i * ((z i).val : R))) ≤ v (ζ - 1) * v (p : C) := by sorry
