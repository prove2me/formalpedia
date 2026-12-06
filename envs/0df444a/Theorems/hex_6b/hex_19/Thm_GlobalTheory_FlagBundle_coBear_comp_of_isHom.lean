-- Prove2me | Theorems.hex_6b.hex_19.Thm_GlobalTheory_FlagBundle_coBear_comp_of_isHom
-- name    : GlobalTheory.FlagBundle.coBear_comp_of_isHom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:14:50.010313+00:00
-- url     : https://prove2.me/theorems/6b193d2f-6201-5c9b-8d02-9100e5869274
-- title:
--   Flag Bundle: co Bear comp of is Hom
-- statement:
--   The Flag Bundle construction uses the co Bear comp of is Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FullFlagBundleMorphismBearsFlagsOfGeneric.lean#L10-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FullFlagBundleMorphismBearsFlagsOfGeneric.lean#L10-L38

import Mathlib
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_0f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagCommonClosedPointOfGenericStatement
import Definitions.hex_15.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointsCarryCommonFlagSpectrumMapFieldExtStatement
import Definitions.hex_75.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FullFlagBundleMorphismBearsFlagsOfGeneric
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle
open Classical
open GlobalTheory GlobalTheory.FlagBundle

theorem GlobalTheory.FlagBundle.coBear_comp_of_isHom : ∀ (F : Type) [Field F] (ι : Type) [Fintype ι] (m : ι → ℕ) (X Y₁ Y₂ : Var F) (Eb : Fr (ratOf X) m 0) (S₁ : Fr (ratOf Y₁) m m) (φ₁ : X.Fn →ₐ[F] Y₁.Fn) (f₁ : Y₁.X ⟶ X.X) (S₂ : Fr (ratOf Y₂) m m) (φ₂ : X.Fn →ₐ[F] Y₂.Fn) (f₂ : Y₂.X ⟶ X.X), Reps Eb S₁ φ₁ f₁ → Reps Eb S₂ φ₂ f₂ → ∀ ψ : Y₂.Fn →ₐ[F] Y₁.Fn, ψ.comp φ₂ = φ₁ → CoBear Eb S₁ φ₁ S₂ φ₂ ((ratOf Y₁).pt ≫ f₁) (ratOf Y₁).pt (spMap ψ.toRingHom ≫ (ratOf Y₂).pt) → ∀ g : Y₁.X ⟶ Y₂.X, (ratOf Y₂).IsHom (ratOf Y₁) ψ g → ∀ (K : Type) [Field K] (p : Sp K ⟶ Y₁.X), CoBear Eb S₁ φ₁ S₂ φ₂ (p ≫ f₁) p (p ≫ g) := by sorry
