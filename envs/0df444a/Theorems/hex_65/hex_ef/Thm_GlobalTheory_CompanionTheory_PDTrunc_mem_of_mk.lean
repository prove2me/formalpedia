-- Prove2me | Theorems.hex_65.hex_ef.Thm_GlobalTheory_CompanionTheory_PDTrunc_mem_of_mk
-- name    : GlobalTheory.CompanionTheory.PDTrunc.mem_of_mk
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:08:30.065502+00:00
-- url     : https://prove2.me/theorems/65ef29e8-0b5b-5f52-a67e-b70ddd8e3fde
-- title:
--   PDTrunc: mem of mk
-- statement:
--   The PDTrunc construction uses the mem of mk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FilteredCohomologyRestrictionBijective.lean#L203-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FilteredCohomologyRestrictionBijective.lean#L203-L209

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_64.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDTrunc
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} {Q Q' : ObjectProperty (Thick (nlFun γ 0 X q κ))}

theorem GlobalTheory.CompanionTheory.PDTrunc.mem_of_mk (T : Thick (nlFun γ 0 X q κ)) {s t : ℕ} (hs : 1 ≤ s) (ht : t ≤ s) {y : T.B}
    (hy : Ideal.Quotient.mk (T.pdPow s) y ∈ (qT T hs).pdPow t) : y ∈ T.pdPow t := by sorry
