-- Prove2me | Theorems.hex_b4.hex_83.Thm_GlobalTheory_CompanionTheory_NlZar_sq_surj
-- name    : GlobalTheory.CompanionTheory.NlZar.sq_surj
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T08:26:46.374702+00:00
-- url     : https://prove2.me/theorems/b48374db-7a9f-5444-8734-3e48e70e6120
-- title:
--   Nl Zar: sq surj
-- statement:
--   The Nl Zar construction uses the sq surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechRefinementCohomologyBijective.lean#L87-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechRefinementCohomologyBijective.lean#L87-L96

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_4e.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InOpenOfThickeningMorphism
import Definitions.hex_51.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechRefinementCohomologyBijective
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
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NlZar
universe w v u
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable {A : C ⥤ CommAlgCat.{0} R}

theorem GlobalTheory.CompanionTheory.NlZar.sq_surj (a b : IdF A) {T' L : C} (l : T' ⟶ L) (d : A.obj T')
    (h : ∀ y ∈ a.S L, ∃ (n : ℕ), ∃ x ∈ a.S T', (A.map l).hom (d ^ n) * y = (A.map l).hom x)
    (y : (sq a b).obj L) : ∃ (n : ℕ) (x : (sq a b).obj T'),
      (sqAct a b).ρ _ ((A.map l).hom (d ^ n)) y = ((sq a b).map l).hom x := by sorry
