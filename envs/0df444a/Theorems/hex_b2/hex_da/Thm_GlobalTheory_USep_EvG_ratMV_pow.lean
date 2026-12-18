-- Prove2me | Theorems.hex_b2.hex_da.Thm_GlobalTheory_USep_EvG_ratMV_pow
-- name    : GlobalTheory.USep.EvG.ratMV_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T01:34:56.849022+00:00
-- url     : https://prove2.me/theorems/b2da6be8-468a-58b2-a9e8-1ebbcd28f79d
-- title:
--   Ev G: rat MV pow
-- statement:
--   The Ev G construction uses the rat MV pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjV.lean#L150-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjV.lean#L150-L154

import Mathlib
import Definitions.hex_44.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SepAtBIff
import Definitions.hex_35.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDominantToUnitLeft
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueScalar
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_82.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValMemOfCorrPull
import Definitions.hex_9d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ValuationThetaRatioEqBilinear
import Definitions.hex_74.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FromBaseWith
import Definitions.hex_d4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenOfIsoRel
import Definitions.hex_fd.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionNe
import Definitions.hex_93.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecScalOneVal
import Definitions.hex_26.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjV
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.USep
open GlobalTheory.Poinc.ThetaOne GlobalTheory.Poinc.Sep GlobalTheory.UT GlobalTheory.FieldBaseChange
open GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.PolDeg GlobalTheory.Poinc.Sep.Coef
noncomputable section
open GlobalTheory GlobalTheory.USep GlobalTheory.USep.EvG
variable {V₁ W₀ K : Type} [CommRing V₁] [CommRing W₀] [Field K] {A : Over (Sp V₁)} [GrpObj A] {B₀ : Over (Sp W₀)}
  [GrpObj B₀] (f : W₀ →+* V₁) (β : A.left ⟶ B₀.left)
variable (ev : V₁ →+* K) (k₀ : Subfield K)
variable {f β ev k₀}

theorem GlobalTheory.USep.EvG.ratMV_pow (hP : PtsVia f β) (hk : ∀ a, ev (f a) ∈ k₀) (h1 : RatPV β k₀ (1 : Over.mk (spMap ev) ⟶ A).left)
    {x : Over.mk (spMap ev) ⊗ A ⟶ A} (hx : RatMV β ev k₀ x.left) (n : ℕ) : RatMV β ev k₀ (x ^ n).left := by sorry
