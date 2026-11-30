-- Prove2me | Theorems.hex_67.hex_06.Thm_CrystallineSemistableComparison_P_cup_pull
-- name    : CrystallineSemistableComparison.P.cup_pull
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:30:44.040131+00:00
-- url     : https://prove2.me/theorems/6706b656-4769-5efd-95ca-9c783626458d
-- title:
--   P: cup pull
-- statement:
--   The P construction uses the cup pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/TotPairing.lean#L280-L289
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/CechPairings/TotPairing.lean#L280-L289

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_f8.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TotalComplexPairingSign
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
universe w w' w'' t t' v u v' u' v'' u''

theorem CrystallineSemistableComparison.P.cup_pull : ∀ {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] {F₁ : C ⥤ ModuleCat.{w} R} {F₂ : C ⥤ ModuleCat.{w'} R} {F₃ : C ⥤ ModuleCat.{w''} R} {E₁ : C' ⥤ ModuleCat.{t} R'} {E₂ : C' ⥤ ModuleCat.{t'} R'} {E₃ : C' ⥤ ModuleCat.{u''} R'} (P : Pairing F₁ F₂ F₃) (Q : Pairing E₁ E₂ E₃) (G : C' ⥤ C) (τ₁ : ∀ T, F₁.obj (G.obj T) →ₛₗ[σ] E₁.obj T) (τ₂ : ∀ T, F₂.obj (G.obj T) →ₛₗ[σ] E₂.obj T) (τ₃ : ∀ T, F₃.obj (G.obj T) →ₛₗ[σ] E₃.obj T) h₁ h₂ h₃, (∀ T x y, τ₃ T (P.μ _ x y) = Q.μ T (τ₁ T x) (τ₂ T y)) → ∀ {p q n : ℕ} (h : p + q = n) x y, (Mor.mk G τ₃ h₃ : Mor F₃ E₃ σ).pull n (P.cup h x y) = Q.cup h ((Mor.mk G τ₁ h₁ : Mor F₁ E₁ σ).pull p x) ((Mor.mk G τ₂ h₂ : Mor F₂ E₂ σ).pull q y) := by sorry
