-- Prove2me | Theorems.hex_87.hex_d8.Thm_GlobalTheory_CompanionTheory_AltForm_cx_sub
-- name    : GlobalTheory.CompanionTheory.AltForm.cx_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T17:07:11.494774+00:00
-- url     : https://prove2.me/theorems/87d8fb0a-8381-51cb-9756-781e21b55411
-- title:
--   Alt Form: cx sub
-- statement:
--   The Alt Form construction uses the cx sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormAlternating.lean#L602-L606
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormAlternating.lean#L602-L606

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

theorem GlobalTheory.CompanionTheory.AltForm.cx_sub (hc : E.GrConst Fil) (σ σ' : ∀ T : C, E.D ⟶ T) {q : ℕ} {x : Φ.A.obj E.D} (hx : x ∈ (Fil q).S E.D) :
    In (Fil ((q + 1 : ℕ) : ℤ)) (cx E σ' x - cx E σ x) := by sorry
