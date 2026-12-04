-- Prove2me | Theorems.hex_49.hex_25.Thm_GlobalTheory_CompanionTheory_AltForm_Cob_cp_right
-- name    : GlobalTheory.CompanionTheory.AltForm.Cob.cp_right
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T08:13:40.286452+00:00
-- url     : https://prove2.me/theorems/49254489-abce-50cd-904a-1f05008997df
-- title:
--   Cob: cp right
-- statement:
--   The Cob construction uses the cp right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormAlternating.lean#L222-L241
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormAlternating.lean#L222-L241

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

theorem GlobalTheory.CompanionTheory.AltForm.Cob.cp_right (hF : IsFil Φ Fil) {m n p k q : ℕ} (h : n + p = k) {z : Co Φ.A n} {y : Co Φ.A p}
    (hz : Cob Fil m n z) (hy : In (Fil (q : ℤ)) y) (hdy : In (Fil ((q + 1 : ℕ) : ℤ)) (dd p y)) :
    Cob Fil (m + q) k (cp h z y) := by sorry
