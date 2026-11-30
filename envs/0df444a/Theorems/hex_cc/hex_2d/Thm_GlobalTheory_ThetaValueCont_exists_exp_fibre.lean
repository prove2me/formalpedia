-- Prove2me | Theorems.hex_cc.hex_2d.Thm_GlobalTheory_ThetaValueCont_exists_exp_fibre
-- name    : GlobalTheory.ThetaValueCont.exists_exp_fibre
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T03:03:45.362549+00:00
-- url     : https://prove2.me/theorems/cc2d9775-8d8f-5906-8f8a-e41af921185f
-- title:
--   Theta Value Cont: exists exp fibre
-- statement:
--   The Theta Value Cont construction uses the exists exp fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ContinuousOnThetaFrameValueHolomorphicFamily.lean#L75-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/ContinuousOnThetaFrameValueHolomorphicFamily.lean#L75-L102

import Mathlib
import Definitions.hex_21.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_KeyFormula_KaRuleK
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_46.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_IsPluriharmonicSiegel
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_da.hex_c7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_MapsAtLeA
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_32.hex_ac.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SymplecticGenerators_SymplecticCharacters_OneEqSpTranslZero
import Definitions.hex_71.hex_24.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ThetaFrameValueIndependentNormalForm
import Definitions.hex_66.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsNormalOfWeil
import Definitions.hex_7b.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsRelativeExpOfParts
import Definitions.hex_42.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LatContMapContinuous
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Definitions.hex_af.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ContinuousOnThetaFrameValueHolomorphicFamily
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open GlobalTheory.KeyPow GlobalTheory.KeyKa
open Filter Topology
open scoped Matrix
open GlobalTheory GlobalTheory.ThetaValueCont
open GlobalTheory.LocLift GlobalTheory.TangentOrigin

theorem GlobalTheory.ThetaValueCont.exists_exp_fibre (hT : ThetaUnifAV) {S : Type} [CommRing S] (y : KeyIn S) (f : S →+* ℂ) (x : KeyIn ℂ)
    (hx : KeyPB x y f) : ∃ (e : (Fin y.P.g → ℂ) → (Over.mk (spMap f) ⟶ y.P.A)) (Λ : Submodule ℤ (Fin y.P.g → ℂ))
      (EF : LinearMap.BilinForm ℤ Λ) (bs : Module.Basis (Fin y.P.g ⊕ Fin y.P.g) ℤ Λ), IsExp (spMap f) e ∧
      IsSymplecticBasis (-EF) bs ∧ Submodule.span ℝ (Λ : Set (Fin y.P.g → ℂ)) = ⊤ ∧ (∀ z, e z = 1 ↔ z ∈ Λ) ∧
      ∀ (k : ℕ) (a a₂ : Λ) (c : ℂˣ), 0 < k →
        (c : ℂ) = Complex.exp (-(2 * Real.pi * Complex.I) * (EF a a₂ : ℂ) / k) →
        Out.WeilIs y.P.A y.P.L k (e ((k : ℂ)⁻¹ • (a : Fin y.P.g → ℂ))) (e ((k : ℂ)⁻¹ • (a₂ : Fin y.P.g → ℂ)))
          (unitOn c) := by sorry
