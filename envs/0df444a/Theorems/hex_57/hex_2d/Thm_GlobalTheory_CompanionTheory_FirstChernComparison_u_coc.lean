-- Prove2me | Theorems.hex_57.hex_2d.Thm_GlobalTheory_CompanionTheory_FirstChernComparison_u_coc
-- name    : GlobalTheory.CompanionTheory.FirstChernComparison.u_coc
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T07:16:11.402756+00:00
-- url     : https://prove2.me/theorems/572de975-2d19-5a6f-8893-7fb2ba432106
-- title:
--   First Chern Comparison: u coc
-- statement:
--   The First Chern Comparison construction uses the u coc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitsAbs.lean#L60-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitsAbs.lean#L60-L80

import Mathlib
import Definitions.hex_6e.hex_25.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_CompatH
import Definitions.hex_d5.hex_1f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_IsFirstChernClassOfLineBundle
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_d8.hex_48.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitsAbs
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9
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
open CategoryTheory AlgebraicGeometry DividedPowers GroundTheory.PAdicHodge GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.PAlg CrystallineSemistableComparison.B
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FirstChernComparison
open CrystallineSemistableComparison.CH
universe w w' u v u' v' u'' v''
variable {X : Scheme.{0}}

theorem GlobalTheory.CompanionTheory.FirstChernComparison.u_coc (D : E.LineData X) {U₀ U₁ U₂ : Type} [CommRing U₀] [CommRing U₁] [CommRing U₂]
    (f₁ : U₀ →+* U₁) (f₂ : U₁ →+* U₂) (f₃ : U₀ →+* U₂) (hf : f₃ = f₂.comp f₁)
    (p₀ : Spec (CommRingCat.of U₀) ⟶ D.Y) (p₁ : Spec (CommRingCat.of U₁) ⟶ D.Y) (p₂ : Spec (CommRingCat.of U₂) ⟶ D.Y)
    (h₁ : (Spec.map (CommRingCat.ofHom f₁) ≫ p₀) ≫ D.f = p₁ ≫ D.f)
    (h₂ : (Spec.map (CommRingCat.ofHom f₂) ≫ p₁) ≫ D.f = p₂ ≫ D.f)
    (h₃ : (Spec.map (CommRingCat.ofHom f₃) ≫ p₀) ≫ D.f = p₂ ≫ D.f) :
    f₂ ((Scheme.ΓSpecIso (CommRingCat.of U₁)).hom.hom (D.u _ _ h₁)) *
      (Scheme.ΓSpecIso (CommRingCat.of U₂)).hom.hom (D.u _ _ h₂) =
      (Scheme.ΓSpecIso (CommRingCat.of U₂)).hom.hom (D.u _ _ h₃) := by sorry
