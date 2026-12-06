-- Prove2me | Theorems.hex_8f.hex_3c.Thm_GlobalTheory_Published_AbVarRed_exists_cm_curve
-- name    : GlobalTheory.Published.AbVarRed.exists_cm_curve
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:03:19.630433+00:00
-- url     : https://prove2.me/theorems/8f3cf211-a450-5538-93b2-0ae9bc500b97
-- title:
--   Ab Var Red: exists cm curve
-- statement:
--   The Ab Var Red construction uses the exists cm curve property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/TateUnramifiedOfTorsionUnramified.lean#L256-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/Divisors₂/TateUnramifiedOfTorsionUnramified.lean#L256-L282

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_b9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MapSmulOfIsHausdorff
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_4b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeSchemeOver
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_f6.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsVariableChangeEisensteinCurve
import Definitions.hex_55.hex_71.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsValuationSubringDominatingSubring
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Published
open AbVarRed IsLocalRing
open GlobalTheory.Published.AbVarRed
open GlobalTheory.CMCurve GlobalTheory.WeierstrassCurve
attribute [local instance] factPrimeFive

theorem GlobalTheory.Published.AbVarRed.exists_cm_curve :
    Finite (ResidueField ℤ_[5]) ∧ ((2 : ℕ) : ResidueField ℤ_[5]) ≠ 0 ∧
    (∃ V : ValuationSubring (AlgebraicClosure ℚ_[5]), IsAbove ℤ_[5] ℚ_[5] V.toSubring) ∧
    IsSepClosure ℚ_[5] (AlgebraicClosure ℚ_[5]) ∧
    ∃ (A : Over (Sp ℚ_[5])) (_ : GrpObj A) (F : Type) (_ : Field F) (_ : NumberField F),
      IsAbelianScheme A ∧ SmoothOfRelativeDimension 1 A.hom ∧ HasCMBy A F ∧
      HasGoodReduction ℤ_[5] ℚ_[5] A ∧ HasPotentialGoodReduction ℤ_[5] ℚ_[5] A := by sorry
