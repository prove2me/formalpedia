-- Prove2me | Theorems.hex_d7.hex_79.Thm_GlobalTheory_PowFibre_exists_powUnif_triv
-- name    : GlobalTheory.PowFibre.exists_powUnif_triv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T06:43:09.475236+00:00
-- url     : https://prove2.me/theorems/d779980a-9ed2-5bf2-bc8b-34112c249afa
-- title:
--   Pow Fibre: exists pow Unif triv
-- statement:
--   The Pow Fibre construction uses the exists pow Unif triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPullbackEllipticModel.lean#L122-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TangentPullbackEllipticModel.lean#L122-L153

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
open PowUnif

theorem GlobalTheory.PowFibre.exists_powUnif_triv {G' G : Over (Sp ℂ)} [GrpObj G'] [GrpObj G] {j : ℕ} (p : Out.IsPowGrp G' G j)
    {L : LB G.left} {g : ℕ} (u : HolUnif G L g) {n : ℕ} (e : Fin j × Fin g ≃ Fin n) :
    ∃ u' : HolUnif G' (Test.trivLB G'.left) n, (∀ z, z ∈ u'.Λ ↔ ∀ i, blockPr e i z ∈ u.Λ) ∧
      ∀ z i, u'.ex z ≫ p.pr i = u.ex (blockPr e i z) := by sorry
