-- Prove2me | Theorems.hex_55.hex_50.Thm_GlobalTheory_CompanionTheory_PDTrunc_unit_bij
-- name    : GlobalTheory.CompanionTheory.PDTrunc.unit_bij
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:59:50.70415+00:00
-- url     : https://prove2.me/theorems/5550b3f0-59aa-583d-8ca1-6dfcd5ceb47a
-- title:
--   PDTrunc: unit bij
-- statement:
--   The PDTrunc construction uses the unit bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FilteredCohomologyRestrictionBijective.lean#L230-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FilteredCohomologyRestrictionBijective.lean#L230-L249

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_64.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijective
import Theorems.hex_c2.hex_42.Thm_CrystallineSemistableComparison_Pb_incl_fil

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

theorem GlobalTheory.CompanionTheory.PDTrunc.unit_bij {s : ℕ} (hs : 1 ≤ s) (hq : ∀ T, Q T → Q' (qT T hs)) (h : Q' ≤ Q) (h0 : ∀ T, Q' T → T.pdPow s = ⊥)
    (r r' : ℤ) (hr : r' ≤ s) (T : Q.FullSubcategory) :
    Function.Bijective fun x => ((incl h).sq (incl_fil h r) (incl_fil h r')).τ ((trunc hs hq).obj T)
      (((sq (sFil Q r) (sFil Q r')).map ((truncAdj hs hq h h0).unit.app T)).hom x) := by sorry
