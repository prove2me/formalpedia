-- Prove2me | Theorems.hex_70.hex_19.Thm_GlobalTheory_OnCoord_eOp_classSum
-- name    : GlobalTheory.OnCoord.eOp_classSum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:20:55.230429+00:00
-- url     : https://prove2.me/theorems/7019900e-f3cd-5cc4-b909-78c33a3a4bd5
-- title:
--   On Coord: e Op class Sum
-- statement:
--   The On Coord construction uses the e Op class Sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SignAtBasePlaceEqEmbedding.lean#L96-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SignAtBasePlaceEqEmbedding.lean#L96-L108

import Mathlib
import Definitions.hex_ea.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ThetaSeriesTies
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Definitions.hex_0f.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ClassPresBasic
import Definitions.hex_2a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthGoodSubProj
import Definitions.hex_9c.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SignAtBasePlaceEqEmbedding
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

theorem GlobalTheory.OnCoord.eOp_classSum {s : ℕ} (hOk : A.fam.Ok s) (hM : R.IsModels) (hP : R.IsThP) (hU : R.LUnif) (hS : R.LStable F)
    (hZ : R.LRatZ F) (h5 : R.LTheta F) (hr : R.LRatTh F) (i : Fin D.R.m) (t : T0) (a : D.what₂.LL)
    {θ : (Fin (srcDim A i t F.P0 F.ψ0⁻¹) → D.what₂.LL) →ₗ[D.what₂.LL] (Fin (R.nW i) → D.what₂.LL)}
    (hθ : IsClassSum R i t F.P0 F.ψ0⁻¹ (D.what₂.embLL a) θ) (x : Fin (srcDim A i t F.P0 F.ψ0⁻¹) → D.what₂.LL) :
    (R.FW i).eOp (fun g => (idemOf A.X).coeff g)
      (θ (((A.MtCSD i t).lvlOp (A.leftGroupActionLift i t) F.P0 F.ψ0⁻¹ (idemOf A.X)).mulVec x)) = a • thetaOp R F i t x := by sorry
