-- Prove2me | Theorems.hex_c8.hex_6f.Thm_P2M_GlobalTheory_ThetaDeform_eval__scale_94417f4cde41
-- name    : P2M_GlobalTheory_ThetaDeform_eval__scale_94417f4cde41
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T04:56:29.686141+00:00
-- url     : https://prove2.me/theorems/c86f6328-5e11-5104-a08e-acbe48ce96db
-- title:
--   P2 M Global Theory Theta Deform eval  scale 94417f4cde41: P2 M Global Theory Theta Deform eval  scale 94417f4cde41
-- statement:
--   The P2 M Global Theory Theta Deform eval  scale 94417f4cde41 construction uses the P2 M Global Theory Theta Deform eval  scale 94417f4cde41 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/TorsionEndomorphisms/ConstantThetaDeformationZero.lean#L68-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/TorsionEndomorphisms/ConstantThetaDeformationZero.lean#L68-L77

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open MvPolynomial
variable {X : Scheme.{0}} {R : Type} [CommRing R] {H : LB X} {m : ℕ}

theorem P2M_GlobalTheory_ThetaDeform_eval__scale_94417f4cde41 {σ A : Type} [CommRing A] (φ : R →+* A) (c : A) (x : σ → A) {F : MvPolynomial σ R}
    {e : ℕ} (hF : F.IsHomogeneous e) : eval₂ φ (fun j => x j * c) F = c ^ e * eval₂ φ x F := by sorry

alias «GlobalTheory».«ThetaDeform».«eval₂_scale» := P2M_GlobalTheory_ThetaDeform_eval__scale_94417f4cde41
