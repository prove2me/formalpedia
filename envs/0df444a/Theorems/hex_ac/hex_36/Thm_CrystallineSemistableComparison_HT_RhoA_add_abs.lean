-- Prove2me | Theorems.hex_ac.hex_36.Thm_CrystallineSemistableComparison_HT_RhoA_add_abs
-- name    : CrystallineSemistableComparison.HT.RhoA.add_abs
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:34:39.824179+00:00
-- url     : https://prove2.me/theorems/ac36c004-8676-54e0-afd2-a70030cb2b39
-- title:
--   Rho A: add abs
-- statement:
--   The Rho A construction uses the add abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/SmulAbs.lean#L79-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/SmulAbs.lean#L79-L86

import Mathlib
import Definitions.hex_60.hex_c1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RhoExA
import Definitions.hex_df.hex_ca.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_BcOnFalse
import Definitions.hex_68.hex_cb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_SmoothGaloisGeometry_NormLtOneOfIrreducible
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
import Definitions.hex_2d.hex_82.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SmulAbs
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
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb
open CrystallineSemistableComparison.HT.RhoA
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable {A B Λ : Type} [CommRing A] [CommRing B] [CommRing Λ] {ι : A →+* B} {Z W : Type 1} [AddCommGroup Z] [Module A Z]
  [AddCommGroup W] [Module B W] (b : Z →ₛₗ[ι] W) {Zn : ℕ → Type 1} [∀ n, AddCommGroup (Zn n)] [∀ n, Module A (Zn n)]
  (red : ∀ n, Z →ₗ[A] Zn n) (l : ℕ)

theorem CrystallineSemistableComparison.HT.RhoA.add_abs (x y : ∀ n, Zn n) (w w' : W) (h : ∃ (e : ℕ) (z : Z), (∀ n, red n z = (l : A) ^ e • x n) ∧ (l : B) ^ e • w = b z)
    (h' : ∃ (e : ℕ) (z : Z), (∀ n, red n z = (l : A) ^ e • y n) ∧ (l : B) ^ e • w' = b z) :
    ∃ (e : ℕ) (z : Z), (∀ n, red n z = (l : A) ^ e • (x n + y n)) ∧ (l : B) ^ e • (w + w') = b z := by sorry
