-- Prove2me | Theorems.hex_c0.hex_32.Thm_GlobalTheory_ThetaDeform_gs_eval
-- name    : GlobalTheory.ThetaDeform.gs_eval
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:00:51.988106+00:00
-- url     : https://prove2.me/theorems/c032c092-5e22-4a77-8359-68ba94a6d7fc
-- title:
--   Theta Deform: gs eval
-- statement:
--   The Theta Deform construction uses the gs eval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/TorsionEndomorphisms/ConstantThetaDeformationZero.lean#L85-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/TorsionEndomorphisms/ConstantThetaDeformationZero.lean#L85-L94

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_39.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsSecNonzeroLocusEqOfLbIso
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_LogHermFormOfUnitDiscriminant
import Definitions.hex_20.hex_11.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_AppLESurjective
import Definitions.hex_c8.hex_e0.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ConstantThetaDeformationZero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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

theorem GlobalTheory.ThetaDeform.gs_eval (f : X ⟶ Sp R) (y : X) (U : X.Opens) (h : y ∈ U) (x : Fin (m + 1) → Γ(X, U))
    (F : MvPolynomial (Fin (m + 1)) R) : gs (𝟙 X) y U (eval₂Hom (AbLaw.cst f U) x F) =
      eval₂ ((ThetaDeform.germAt y ⊤ (TopologicalSpace.Opens.mem_top y)).comp (AbLaw.cst f ⊤)) (fun j => gs (𝟙 X) y U (x j)) F := by sorry
