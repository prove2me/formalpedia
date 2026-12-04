-- Prove2me | Theorems.hex_61.hex_40.Thm_GlobalTheory_SecAlg_Given_sval_eq
-- name    : GlobalTheory.SecAlg.Given.sval_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:28:24.677257+00:00
-- url     : https://prove2.me/theorems/614013fa-a5f1-59c7-ab99-5f3cabab1ce6
-- title:
--   Given: sval eq
-- statement:
--   The Given construction uses the sval eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsUniqueSec.lean#L55-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsUniqueSec.lean#L55-L64

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_NonemptyPerfectSectionsComplexOfSmoothProjStatement
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_b3.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSec
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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

theorem GlobalTheory.SecAlg.Given.sval_eq {π₁ : X₁ ⟶ X} {f₁ : X₁ ⟶ Spec (CommRingCat.of R₁)} {v : Fin P.a → R₁}
    {s₁ : LB.Sec (N.pull π₁)} {π₂ : X₂ ⟶ X} {f₂ : X₂ ⟶ Spec (CommRingCat.of R₂)} {s₂ : LB.Sec (N.pull π₂)}
    (h : R₁ →+* R₂) (r : X₂ ⟶ X₁) (hπ : r ≫ π₁ = π₂) (hf : r ≫ f₁ = f₂ ≫ Spec.map (CommRingCat.ofHom h))
    (h₁ : Given P π₁ f₁ v s₁) (h₂ : Given P π₂ f₂ (fun k => h (v k)) s₂) (z : X₂) {J : (X₂ ⟶ X) → N.ι}
    (hJ : Good N z J) : Geo.Tor.sval s₁ r z J = Geo.Tor.sval s₂ (𝟙 _) z J := by sorry
