-- Prove2me | Theorems.hex_8c.hex_b9.Thm_GlobalTheory_AdForm_TwTest_bad_finite
-- name    : GlobalTheory.AdForm.TwTest.bad_finite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T14:50:06.46847+00:00
-- url     : https://prove2.me/theorems/8cb9d135-f956-5c49-a0ca-82ae91854537
-- title:
--   Tw Test: bad finite
-- statement:
--   The Tw Test construction uses the bad finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ChartIndexInjectiveOffLastStep.lean#L41-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ChartIndexInjectiveOffLastStep.lean#L41-L44

import Mathlib
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotTopPtOne
import Definitions.hex_e6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPointOfDecoratedLatticeUnique
import Definitions.hex_6b.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartIndexInjectiveOffLastStep
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_cd.hex_82.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_bad_finite
import Theorems.hex_d7.hex_a7.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_bad_finite
import Theorems.hex_cb.hex_5a.Thm_Formalism_MainNotions_BridgeLemma_bad_finite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixPer GlobalTheory.KJInf GlobalTheory.SeeSaw
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.TwTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre} {I : TC B X} {l : I.Laws} {Z : TC.Later B (I.cols l)} {u : B.Word} {a : I.ι} {Ch : ℕ → Type}
  {A : TwDat I l Z u a Ch}

theorem GlobalTheory.AdForm.TwTest.bad_finite (hA : A.Is) (hG : (Formalism.L2.Forms.badG (I.rec7 l Z)).Finite) {j : ℕ} (hj : j ≤ B.R.m) : (A.bad j).Finite := by sorry
