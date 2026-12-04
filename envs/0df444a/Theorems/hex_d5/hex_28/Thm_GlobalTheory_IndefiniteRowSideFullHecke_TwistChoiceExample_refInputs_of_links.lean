-- Prove2me | Theorems.hex_d5.hex_28.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_refInputs_of_links
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample.refInputs_of_links
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:43:06.731483+00:00
-- url     : https://prove2.me/theorems/d528eafe-00e3-5fe1-aa85-df0cfa6dc48d
-- title:
--   Twist Choice Example: ref Inputs of links
-- statement:
--   The Twist Choice Example construction uses the ref Inputs of links property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TwistChoiceExample.lean#L73-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TwistChoiceExample.lean#L73-L108

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_e3.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistChoiceExample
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
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample
open Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.Indef Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {Bs : DefBase K} {A : DefAmb Bs}
  {fc : DefSub A → DefFace Bs}

theorem GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample.refInputs_of_links (X : CxData A) (cr : Crd A fc) (wf : (lv (fc X.zs) false).WF) (hM : X.MLat false)
    (hK : X.KForm false) (hE : X.EWnorm false) (hp : X.H4pos) (h5 : X.H5 cr false) (hr : X.RATth cr false) :
    RefInputs X cr := by sorry
