-- Prove2me | Theorems.hex_89.hex_08.Thm_GlobalTheory_CM_ExStModel_phi_ne_one
-- name    : GlobalTheory.CM.ExStModel.phi_ne_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:22:45.192768+00:00
-- url     : https://prove2.me/theorems/8908d5a3-5920-4a6b-a602-b31233aa0a9f
-- title:
--   Ex St Model: phi ne one
-- statement:
--   The Ex St Model construction uses the phi ne one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/PhiNeOne.lean#L55-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/PhiNeOne.lean#L55-L83

import Mathlib
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_fb.hex_8d.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_PhiNeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.ExStModel
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}

theorem GlobalTheory.CM.ExStModel.phi_ne_one (hS : CMExistsSt) (D : Datum H) (l : Level H) (Xo : Moduli D l)
    (g : ℕ) (ty : Fin g → (E →+* ℂ)) (FU : FamilyUnif Xo (algebraMap (KA l) ℂ) ty) (i : Fin FU.n)
    (Pe : (FU.Di i).La →+ (Fin g → ℂ)) (hP : IsPeriod (FU.Di i) ty Pe) (Z : CMLat hP D.p D.q) :
    ∃ (K₁ : IntermediateField ℚ ℂ) (_ : NumberField K₁) (ρ : 𝓞 K₁) (X : CMObj H K₁ ρ (algebraMap K₁ ℂ) D.p D.q),
      X.hh = Z.hh ∧ ∀ j, Z.f j ≠ 0 → X.φ j ≠ 1 := by sorry
