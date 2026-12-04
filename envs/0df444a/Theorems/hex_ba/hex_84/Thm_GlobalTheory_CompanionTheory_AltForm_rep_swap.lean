-- Prove2me | Theorems.hex_ba.hex_84.Thm_GlobalTheory_CompanionTheory_AltForm_rep_swap
-- name    : GlobalTheory.CompanionTheory.AltForm.rep_swap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T17:06:58.927829+00:00
-- url     : https://prove2.me/theorems/ba84efe1-4f5d-507e-821c-e1665a548e88
-- title:
--   Alt Form: rep swap
-- statement:
--   The Alt Form construction uses the rep swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormAlternating.lean#L624-L637
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormAlternating.lean#L624-L637

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_67.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NegOnePowBoundaryTermsCancel
import Definitions.hex_58.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CupAssocC
import Definitions.hex_c5.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormAlternating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AltForm
noncomputable section
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
variable {Φ : PDF R C} {Fil : ℤ → IdF Φ.A}
variable {d : ℕ} (E : Frame Φ d)

theorem GlobalTheory.CompanionTheory.AltForm.rep_swap (hF : IsFil Φ Fil) (σ : ∀ T : C, E.D ⟶ T) (hc : E.GrConst Fil) {j q : ℕ}
    {x : Φ.A.obj E.D} (hx : x ∈ (Fil q).S E.D) (I : Fin (j + 1) → Fin d) (k : Fin j)
    {c : CH.H (gr Fil ((j + 1 + q : ℕ) : ℤ)) (j + 1)}
    (h : Rep (Fil ((j + 1 + q : ℕ) : ℤ)) (Fil (((j + 1 + q : ℕ) : ℤ) + 1)) (E.form σ I x) c) :
    Rep (Fil ((j + 1 + q : ℕ) : ℤ)) (Fil (((j + 1 + q : ℕ) : ℤ) + 1)) (E.form σ (I ∘ Equiv.swap k.castSucc k.succ) x)
      ((-1 : ℤ) • c) := by sorry
