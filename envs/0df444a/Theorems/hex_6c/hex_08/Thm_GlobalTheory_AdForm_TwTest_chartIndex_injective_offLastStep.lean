-- Prove2me | Theorems.hex_6c.hex_08.Thm_GlobalTheory_AdForm_TwTest_chartIndex_injective_offLastStep
-- name    : GlobalTheory.AdForm.TwTest.chartIndex_injective_offLastStep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T14:22:08.520361+00:00
-- url     : https://prove2.me/theorems/6c087ab4-d672-533e-bbcc-d5a24e5ffb74
-- title:
--   Tw Test: chart Index injective off Last Step
-- statement:
--   The Tw Test construction uses the chart Index injective off Last Step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ChartIndexInjectiveOffLastStep.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/ChartIndexInjectiveOffLastStep.lean#L26-L27

import Mathlib
import Definitions.hex_49.hex_08.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevChiEqOne
import Definitions.hex_cd.hex_62.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotTopPtOne
import Definitions.hex_e6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsPointOfDecoratedLatticeUnique
import Definitions.hex_6b.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChartIndexInjectiveOffLastStep
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bc.hex_d4.Thm_Formalism_L2_Th1_D_b0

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

theorem GlobalTheory.AdForm.TwTest.chartIndex_injective_offLastStep (hA : A.Is) {j : ℕ} (hj : j ≤ B.R.m) (h : j + 1 ≠ B.R.m) : Function.Injective (A.b0 j) := by sorry
