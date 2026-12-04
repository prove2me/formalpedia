-- Prove2me | Theorems.hex_84.hex_c7.Thm_GlobalTheory_SecAlg_sval_eq_iff
-- name    : GlobalTheory.SecAlg.sval_eq_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:15:12.52315+00:00
-- url     : https://prove2.me/theorems/84c7bd43-6856-5d30-8d8e-269d01d9916d
-- title:
--   Sec Alg: sval eq iff
-- statement:
--   The Sec Alg construction uses the sval eq iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsUniqueSec.lean#L78-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsUniqueSec.lean#L78-L100

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyPerfectSectionsComplexOfSmoothProjStatement
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_b3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSec
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SecAlg
variable {X X₁ X₂ Z : Scheme.{0}} {R R₁ R₂ : Type} [CommRing R] [CommRing R₁] [CommRing R₂]
variable {p : X ⟶ Spec (CommRingCat.of R)} {N : LB X} (P : Perf p N)
variable {P}

theorem GlobalTheory.SecAlg.sval_eq_iff (hN : N.IsLB) {g₁ : R →+* R₁} {g₂ : R →+* R₂}
    {π₁ : X₁ ⟶ X} {f₁ : X₁ ⟶ Spec (CommRingCat.of R₁)} {π₂ : X₂ ⟶ X} {f₂ : X₂ ⟶ Spec (CommRingCat.of R₂)}
    {E₁ : {v : Fin P.a → R₁ // (P.D₀.map g₁).mulVec v = 0} ≃ LB.Sec (N.pull π₁)}
    {E₂ : {v : Fin P.a → R₂ // (P.D₀.map g₂).mulVec v = 0} ≃ LB.Sec (N.pull π₂)}
    (H₁ : ∀ v, Given P π₁ f₁ v.1 (E₁ v)) (H₂ : ∀ v, Given P π₂ f₂ v.1 (E₂ v))
    (h : R₁ →+* R₂) (hg : h.comp g₁ = g₂) (r : X₂ ⟶ X₁) (hπ : r ≫ π₁ = π₂)
    (hf : r ≫ f₁ = f₂ ≫ Spec.map (CommRingCat.ofHom h)) (s₁ : LB.Sec (N.pull π₁)) (s₂ : LB.Sec (N.pull π₂)) :
    (∀ z J, Good N z J → sval s₁ r z J = sval s₂ (𝟙 _) z J) ↔
      ∀ k, h ((E₁.symm s₁).1 k) = (E₂.symm s₂).1 k := by sorry
