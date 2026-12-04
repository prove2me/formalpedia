-- Prove2me | Theorems.hex_8b.hex_f8.Thm_Formalism_IndefR_Obj_covol_of_leaves
-- name    : Formalism.IndefR.Obj.covol_of_leaves
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T12:16:39.650579+00:00
-- url     : https://prove2.me/theorems/8bf8bce8-4dd7-586f-a9d3-a4dc40fd55c4
-- title:
--   Obj: covol of leaves
-- statement:
--   The Obj construction uses the covol of leaves property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LeafObjects/LatticeFramesAtBaseLevel.lean#L254-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LeafObjects/LatticeFramesAtBaseLevel.lean#L254-L263

import Definitions.hex_ea.hex_c0.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_MirabolicInclusion
import Definitions.hex_ab.hex_0f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundSingleLiftOfDefinitions
import Definitions.hex_1c.hex_93.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_LatticeFramesAtBaseLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Obj
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.DivisionValues Formalism.IndefR.Links Formalism.IndefR.Arith
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
attribute [instance] SlopeArithmeticParameters.fι SlopeArithmeticParameters.nι
variable (R : RealDat D A Ks) (F : Face D A) (I : OnIn R) (J : SlopeArithmeticParameters R) (hd : NeZero D.host.d)

theorem Formalism.IndefR.Obj.covol_of_leaves (Ca Cb Cf Cc C1 Cm Cn : ℝ) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCf : 0 ≤ Cf) (hCc : 0 ≤ Cc)
    (hC1 : 0 ≤ C1) (hCm : 0 ≤ Cm) (C CH : ℝ) (hC : C = slopeBoundConstant Ca Cb Cf Cc C1 Cm)
    (hL : SlopeBoundConditions R F I J hd Ca Cb Cf Cc C1 Cm Cn) (hD : 0 < (Sb R F).D) (hdW : ∀ j, (Sb R F).dW j = (Sb R F).D)
    (hF : (Sb R F).Frames) (hT : ScaleTies (F.fc (R.toCx F).zs).Z (slopeParameters R F I J hd) (liftSlopeData R F I J hd)) :
    R.LCovol F C CH := by sorry
