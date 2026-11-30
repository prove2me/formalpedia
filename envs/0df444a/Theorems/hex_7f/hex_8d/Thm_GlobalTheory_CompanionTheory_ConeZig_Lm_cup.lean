-- Prove2me | Theorems.hex_7f.hex_8d.Thm_GlobalTheory_CompanionTheory_ConeZig_Lm_cup
-- name    : GlobalTheory.CompanionTheory.ConeZig.Lm_cup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:56:26.129758+00:00
-- url     : https://prove2.me/theorems/7f8dae15-f792-5b18-85d1-9a5108531c68
-- title:
--   Cone Zig: Lm cup
-- statement:
--   The Cone Zig construction uses the Lm cup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NegOneSmulCancel.lean#L58-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NegOneSmulCancel.lean#L58-L62

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_9b.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvMemOf
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZigzagCompat
import Definitions.hex_9a.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegOneSmulCancel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZig
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (A : C ⥤ CommAlgCat.{0} R)
variable {A}

theorem GlobalTheory.CompanionTheory.ConeZig.Lm_cup {a b c : IdF A} (habc : ∀ (T : C) (x y : A.obj T), x ∈ a.S T → y ∈ b.S T → x * y ∈ c.S T)
    {U : ObjectProperty C} {p q n : ℕ} (e : p + q = n) {x : Ch A U p} {y : Ch A U q}
    (hx : x ∈ Lm a U p) (hy : y ∈ Lm b U q) : (CH.mulP (U.ι ⋙ A)).cupC e x y ∈ Lm c U n := by sorry
