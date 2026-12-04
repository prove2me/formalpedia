-- Prove2me | Theorems.hex_77.hex_49.Thm_P2M_GlobalTheory_CompanionTheory_NlZar_locNHom___cf704a59afb4
-- name    : P2M_GlobalTheory_CompanionTheory_NlZar_locNHom___cf704a59afb4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:59:28.664622+00:00
-- url     : https://prove2.me/theorems/7749851b-b5a9-5b6d-ba37-f439271394b1
-- title:
--   P2 M Global Theory Companion Theory Nl Zar loc NHom   cf704a59afb4: P2 M Global Theory Companion Theory Nl Zar loc NHom   cf704a59afb4
-- statement:
--   The P2 M Global Theory Companion Theory Nl Zar loc NHom   cf704a59afb4 construction uses the P2 M Global Theory Companion Theory Nl Zar loc NHom   cf704a59afb4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechRefinementCohomologyBijective.lean#L163-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechRefinementCohomologyBijective.lean#L163-L164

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
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {p : ℕ} {X : Scheme.{0}}
    {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I}

theorem P2M_GlobalTheory_CompanionTheory_NlZar_locNHom___cf704a59afb4 (T : Thick (nlFun γ p X q κ)) (a : T.B) :
    (locNHom T a).φ = algebraMap T.B (Localization.Away a) := by sorry

alias «GlobalTheory».«CompanionTheory».«NlZar».«locNHom_φ» := P2M_GlobalTheory_CompanionTheory_NlZar_locNHom___cf704a59afb4
