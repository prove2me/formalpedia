-- Prove2me | Theorems.hex_bf.hex_9d.Thm_GroundTheory_Arith_SchemeCoh_ProjHom_corr_comp
-- name    : GroundTheory.Arith.SchemeCoh.ProjHom.corr_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T07:58:10.377987+00:00
-- url     : https://prove2.me/theorems/bf9dd9cd-2eb0-5d53-9d4d-86224a360fc3
-- title:
--   Proj Hom: corr comp
-- statement:
--   The Proj Hom construction uses the corr comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ProjHom.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ArithmeticGeometry/SchemeCohomology/ProperCohomology/ProjHom.lean#L85-L90

import Mathlib
import Definitions.hex_cf.hex_38.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_TwistingSheaf
import Definitions.hex_ce.hex_02.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ProjHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open AlgebraicGeometry CategoryTheory Limits Opposite HomogeneousLocalization
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
universe u
noncomputable section
variable {σ : Type*} {A : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]
open GroundTheory.Arith.SchemeCoh.ProjHom
variable {X : Scheme.{u}}
variable (f : A →+* Γ(X, ⊤)) (hf : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.map f = ⊤)

theorem GroundTheory.Arith.SchemeCoh.ProjHom.corr_comp {Y : Scheme.{u}} (h : Y ⟶ X) (g : X ⟶ Proj 𝒜) (r : A) {V : X.Opens}
    {W : Y.Opens} (hV : V ≤ g ⁻¹ᵁ Proj.basicOpen 𝒜 r) (hW : W ≤ h ⁻¹ᵁ V) :
    corr 𝒜 (h ≫ g) r W (hW.trans ((TopologicalSpace.Opens.map h.base).map (homOfLE hV)).le) =
      corr 𝒜 g r V hV ≫ (h.resLE V W hW).appTop := by sorry
