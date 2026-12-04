-- Prove2me | Theorems.hex_8d.hex_38.Thm_P2M_GlobalTheory_CompanionTheory_ZarCosieve_comp___016c5185fa80
-- name    : P2M_GlobalTheory_CompanionTheory_ZarCosieve_comp___016c5185fa80
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T19:36:17.141315+00:00
-- url     : https://prove2.me/theorems/8d38f5a2-b60c-5278-b09a-6a3f0de034c5
-- title:
--   P2 M Global Theory Companion Theory Zar Cosieve comp   016c5185fa80: P2 M Global Theory Companion Theory Zar Cosieve comp   016c5185fa80
-- statement:
--   The P2 M Global Theory Companion Theory Zar Cosieve comp   016c5185fa80 construction uses the P2 M Global Theory Companion Theory Zar Cosieve comp   016c5185fa80 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CohomologyRestrictionBetweenStableFamilies.lean#L50-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CohomologyRestrictionBetweenStableFamilies.lean#L50-L50

import Mathlib
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Definitions.hex_ee.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CrystallineSiteZariskiCoveredByAtlas
import Definitions.hex_a1.hex_9f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_PolynomialSiteTraces_AdmissibleMap
import Definitions.hex_ed.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CohomologyRestrictionBetweenStableFamilies
import Theorems.hex_2a.hex_cc.Thm_P2M_GlobalTheory_CompanionTheory_ThickZar_comp___9ede90a03411
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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

theorem P2M_GlobalTheory_CompanionTheory_ZarCosieve_comp___016c5185fa80 {T T' T'' : Thick (nlFun γ p X q κ)} (f : T ⟶ T') (g : T' ⟶ T'') : (f ≫ g).φ = g.φ.comp f.φ := by sorry

alias «GlobalTheory».«CompanionTheory».«ZarCosieve».«comp_φ» := P2M_GlobalTheory_CompanionTheory_ZarCosieve_comp___016c5185fa80
