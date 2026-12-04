-- Prove2me | Theorems.hex_78.hex_10.Thm_GlobalTheory_OnCoord_thG_good
-- name    : GlobalTheory.OnCoord.thG_good
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:20:00.202037+00:00
-- url     : https://prove2.me/theorems/7810569b-2a5c-56a4-91c8-e1c4183ec8aa
-- title:
--   On Coord: th G good
-- statement:
--   The On Coord construction uses the th G good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SignAtBasePlaceEqEmbedding.lean#L56-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SignAtBasePlaceEqEmbedding.lean#L56-L70

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_2a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthGoodSubProj
import Definitions.hex_9c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignAtBasePlaceEqEmbedding
import Theorems.hex_07.hex_8b.Thm_Formalism_MainNotions_WeightFamilies_AdmFK_toF
import Theorems.hex_10.hex_fe.Thm_Formalism_MainNotions_WeightFamilies_MeanLogSupLowerBoundFamilyGivenPolynomial_toF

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
open GlobalTheory GlobalTheory.OnCoord
open NumberField IsDedekindDomain Module
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.DIV.Cons Formalism.L2.Pj Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.EigenvalueLevelCeiling
open Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.IndefR.Cx
open GlobalTheory.FormTies GlobalTheory.OnTies
open GlobalTheory.OntoChain (coordMap thetaMat thetaOp liftLvl liftSub supLat Mir mirIncl uni mirToGL)
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}

theorem GlobalTheory.OnCoord.thG_good {s : ℕ} (hOk : A.fam.Ok s) (hM : R.IsModels) (hS : R.LStable F) (hZ : R.LRatZ F) (i : Fin D.R.m) (t : T0)
    (x : Fin (srcDim A i t F.P0 F.ψ0⁻¹) → D.what₂.LL) :
    R.thG i t (jVx R i t (srcForm A i t F.P0 F.ψ0⁻¹
      (((A.MtCSD i t).lvlOp (A.leftGroupActionLift i t) F.P0 F.ψ0⁻¹ (idemOf A.X)).mulVec x))) =
    R.thG i t (jVx R i t ((A.fam.L i t).toF (liftLvl F) (liftSub R F i t)
      (((A.fam.L i t).lPr (liftLvl F) (liftSub R F i t)).mulVec x))) := by sorry
