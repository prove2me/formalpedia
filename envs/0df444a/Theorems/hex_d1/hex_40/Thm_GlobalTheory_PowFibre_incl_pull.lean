-- Prove2me | Theorems.hex_d1.hex_40.Thm_GlobalTheory_PowFibre_incl_pull
-- name    : GlobalTheory.PowFibre.incl_pull
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:43:09.593021+00:00
-- url     : https://prove2.me/theorems/d14036f9-4552-5796-92bb-c4ebdc186332
-- title:
--   Pow Fibre: incl pull
-- statement:
--   The Pow Fibre construction uses the incl pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPullbackEllipticModel.lean#L107-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPullbackEllipticModel.lean#L107-L116

import Mathlib
import Definitions.hex_d1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsHolomorphicUniformisationPowerThetaKeyDatu
import Definitions.hex_a7.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPolarisedAbelianSchemePower
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_86.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_TestObj
import Definitions.hex_cd.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentPullbackEllipticModel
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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PowFibre
variable {S S' : Scheme.{0}} {G₀ G : Over S} [GrpObj G₀] [GrpObj G] {G₀' G' : Over S'} [GrpObj G₀'] [GrpObj G']
  {j : ℕ} {f : S' ⟶ S} {φ : G'.left ⟶ G.left}

theorem GlobalTheory.PowFibre.incl_pull (p : Out.IsPowGrp G₀ G j) (p' : Out.IsPowGrp G₀' G' j) (h : IsGrpPullback G' G f φ)
    {φ₀ : G₀'.left ⟶ G₀.left} (hw : φ₀ ≫ G₀.hom = G₀'.hom ≫ f)
    (hφ₀ : ∀ i, φ₀ ≫ (p.pr i).left = (p'.pr i).left ≫ φ) (i : Fin j) :
    (incl p' i).left ≫ φ₀ = φ ≫ (incl p i).left := by sorry
