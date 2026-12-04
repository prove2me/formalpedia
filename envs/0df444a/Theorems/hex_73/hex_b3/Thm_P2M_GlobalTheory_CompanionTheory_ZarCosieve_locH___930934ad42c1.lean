-- Prove2me | Theorems.hex_73.hex_b3.Thm_P2M_GlobalTheory_CompanionTheory_ZarCosieve_locH___930934ad42c1
-- name    : P2M_GlobalTheory_CompanionTheory_ZarCosieve_locH___930934ad42c1
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:36:05.330233+00:00
-- url     : https://prove2.me/theorems/73b3cee5-5b01-5721-b112-125dc706c1e9
-- title:
--   P2 M Global Theory Companion Theory Zar Cosieve loc H   930934ad42c1: P2 M Global Theory Companion Theory Zar Cosieve loc H   930934ad42c1
-- statement:
--   The P2 M Global Theory Companion Theory Zar Cosieve loc H   930934ad42c1 construction uses the P2 M Global Theory Companion Theory Zar Cosieve loc H   930934ad42c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CohomologyRestrictionBetweenStableFamilies.lean#L47-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CohomologyRestrictionBetweenStableFamilies.lean#L47-L48

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_ed.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyRestrictionBetweenStableFamilies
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
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Site
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ZarCosieve
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}

theorem P2M_GlobalTheory_CompanionTheory_ZarCosieve_locH___930934ad42c1 (T : Thick (nlFun γ p X q κ)) (a : T.B) :
    (locH T a).φ = algebraMap T.B (Localization.Away a) := by sorry

alias «GlobalTheory».«CompanionTheory».«ZarCosieve».«locH_φ» := P2M_GlobalTheory_CompanionTheory_ZarCosieve_locH___930934ad42c1
