-- Prove2me | Theorems.hex_d7.hex_52.Thm_GlobalTheory_HermTensor_theta_tmul
-- name    : GlobalTheory.HermTensor.theta_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:56:01.276669+00:00
-- url     : https://prove2.me/theorems/d752a230-ffa5-5850-95b0-feab32598678
-- title:
--   Herm Tensor: theta tmul
-- statement:
--   The Herm Tensor construction uses the theta tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ThetaCubIsPullCubical.lean#L399-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ThetaCubIsPullCubical.lean#L399-L405

import Mathlib
import Definitions.hex_57.hex_09.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PullRigIsSymmetric
import Definitions.hex_c2.hex_76.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemUnitaryGroupIffIsIsometry
import Definitions.hex_17.hex_34.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfUnimodular
import Definitions.hex_a1.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLeftInverse
import Definitions.hex_bf.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaCubIsPullCubical
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Serre GlobalTheory.CechPic GlobalTheory.HermTensorLB GlobalTheory.HomComb
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.HermTensor
variable {S : Scheme.{0}} {G A T T' : Over S} [GrpObj G] [IsCommMonObj G] [GrpObj A] [IsCommMonObj A]
variable {O : Type} [CommRing O] [StarRing O] {M : Type} [AddCommGroup M] [Module O M]
  {a : OAct O G} {b : OAct O A} (t : IsTensor A b G a M) (P : Summand O M) (h : HermForm O M)
variable {L : RigLB G} (c : CubicalStr G L) (hadj : IsAdj a L.L) {w : O} (hw : w + star w = 1)
include c hadj hw

theorem GlobalTheory.HermTensor.theta_tmul (m n : M) :
    LBIso (cubeLB A ![fst G G ≫ t.tmul m, snd G G ≫ t.tmul n] (theta t P h w L).L)
      (cubeLB G ![fst G G ≫ a.act (h m n), snd G G] L.L) := by sorry
