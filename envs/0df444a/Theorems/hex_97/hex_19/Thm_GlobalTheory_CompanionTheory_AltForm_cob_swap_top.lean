-- Prove2me | Theorems.hex_97.hex_19.Thm_GlobalTheory_CompanionTheory_AltForm_cob_swap_top
-- name    : GlobalTheory.CompanionTheory.AltForm.cob_swap_top
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:07:00.806491+00:00
-- url     : https://prove2.me/theorems/9719f8b4-5155-5f48-8dba-3181a63cee30
-- title:
--   Alt Form: cob swap top
-- statement:
--   The Alt Form construction uses the cob swap top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormAlternating.lean#L290-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormAlternating.lean#L290-L297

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

theorem GlobalTheory.CompanionTheory.AltForm.cob_swap_top (hF : IsFil Φ Fil) {j : ℕ} {u : Co Φ.A j} (hu : In (Fil (j : ℤ)) u) (hdu : dd j u = 0)
    {a b : Co Φ.A 1} (ha : Coc Fil a) (hb : Coc Fil b) :
    Cob Fil (j + 2) (j + 1 + 1) (cp rfl (cp rfl u a) b + cp rfl (cp rfl u b) a) := by sorry
