-- Prove2me | Theorems.hex_b4.hex_51.Thm_GlobalTheory_mem_vanishingForms_of_ratios
-- name    : GlobalTheory.mem_vanishingForms_of_ratios
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:49:14.915049+00:00
-- url     : https://prove2.me/theorems/b4513f13-f6f0-5571-87ee-66088a1a331c
-- title:
--   Global Theory: mem vanishing Forms of ratios
-- statement:
--   The Global Theory construction uses the mem vanishing Forms of ratios property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/TorsionEndomorphisms/ConstantThetaDeformationZero.lean#L132-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/TorsionEndomorphisms/ConstantThetaDeformationZero.lean#L132-L138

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
variable {s : Fin (m + 1) → H.Sec} {i : Fin (m + 1)} {r : Fin (m + 1) → Γ(X, Out.nonzeroLocus (s i))}

theorem GlobalTheory.mem_vanishingForms_of_ratios (f : X ⟶ Sp R) (hc : ⨆ i, Out.nonzeroLocus (s i) = ⊤)
    (r : ∀ i, Fin (m + 1) → Γ(X, Out.nonzeroLocus (s i))) (hr : ∀ i, IsRatioFamily s i (r i))
    {F : MvPolynomial (Fin (m + 1)) R} {d : ℕ} (hF : F.IsHomogeneous d)
    (h : ∀ i, eval₂Hom (AbLaw.cst f _) (r i) F = 0) : F ∈ vanishingForms f s d := by sorry
