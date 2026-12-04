-- Prove2me | Theorems.hex_a7.hex_05.Thm_GlobalTheory_CompanionTheory_NlZar_zarCov_of
-- name    : GlobalTheory.CompanionTheory.NlZar.zarCov_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:01:06.718969+00:00
-- url     : https://prove2.me/theorems/a705ae06-754f-5151-9462-45d53d00b906
-- title:
--   Nl Zar: zar Cov of
-- statement:
--   The Nl Zar construction uses the zar Cov of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechRefinementCohomologyBijective.lean#L259-L297
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CechRefinementCohomologyBijective.lean#L259-L297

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

theorem GlobalTheory.CompanionTheory.NlZar.zarCov_of {Q₀ : ObjectProperty (Thick (nlFun γ p X q κ))} (𝒱 𝒲 : Set X.Opens) (hc : ∀ W ∈ 𝒲, W ≤ sSup 𝒱)
    (hl : ∀ (T : Thick (nlFun γ p X q κ)) (a : T.B), St Q₀ 𝒲 T → St Q₀ 𝒲 (locN T a))
    (F : (St Q₀ 𝒲).FullSubcategory ⥤ ModuleCat.{0} R)
    (hF : ∀ (T' : (St Q₀ 𝒲).FullSubcategory) {m : ℕ} (f : Fin m → T'.obj.B), Ideal.span (Set.range f) = ⊤ →
      Nonempty (CrystallineSemistableComparison.B.LocMod F T' (fun S => locO hl T' (∏ k ∈ S, f k)) (fun S => locOHom hl T' (∏ k ∈ S, f k)))) :
    CrystallineSemistableComparison.B.ZarCov F (fun T => St Q₀ 𝒱 T.obj) := by sorry
