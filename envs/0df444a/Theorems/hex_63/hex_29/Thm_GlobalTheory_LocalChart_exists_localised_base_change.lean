-- Prove2me | Theorems.hex_63.hex_29.Thm_GlobalTheory_LocalChart_exists_localised_base_change
-- name    : GlobalTheory.LocalChart.exists_localised_base_change
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T03:38:26.263978+00:00
-- url     : https://prove2.me/theorems/63299bcd-ea13-5ee0-b33d-a83edf8a9606
-- title:
--   Local Chart: exists localised base change
-- statement:
--   The Local Chart construction uses the exists localised base change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueCompFormalCompletion.lean#L11-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ResidueCompFormalCompletion.lean#L11-L61

import Mathlib
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_45.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorDomainBirationalStatement
import Definitions.hex_54.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TensorResidueUnramifiedFiniteStatement
import Definitions.hex_b4.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationMaximalIdealMapStatement
import Definitions.hex_9f.hex_63.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalizationResidueFiniteUnramStatement
import Definitions.hex_b0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueCompFormalCompletion
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.LocalChart

theorem GlobalTheory.LocalChart.exists_localised_base_change : ∀ (A B R : Type) [CommRing A] [IsDomain A] [IsLocalRing A] [CommRing B] [IsDomain B] [IsLocalRing B] [CommRing R] [IsDomain R] [IsLocalRing R] (f : A →+* B) (g : A →+* R), IsNoetherianRing A → IsNoetherianRing R → Algebra.EssFiniteType ℤ B → IsLocalHom f → Function.Injective f → (∀ b : B, ∃ a s : A, f s ≠ 0 ∧ f s * b = f a) → IsLocalHom g → GlobalTheory.Toroidal.IsEtaleCompletion g → ((IsLocalRing.residue R).comp g).FormallyUnramified → ∃ (C : Type) (_ : CommRing C) (_ : IsDomain C) (_ : IsLocalRing C) (φ : R →+* C) (ψ : B →+* C), IsNoetherianRing C ∧ IsLocalHom φ ∧ Function.Injective φ ∧ IsLocalHom ψ ∧ Function.Injective ψ ∧ ψ.Flat ∧ (IsLocalRing.maximalIdeal B).map ψ = IsLocalRing.maximalIdeal C ∧ ((IsLocalRing.residue C).comp ψ).Finite ∧ ((IsLocalRing.residue C).comp ψ).FormallyUnramified ∧ ψ.comp f = φ.comp g := by sorry
