-- Prove2me | Theorems.hex_6e.hex_27.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_W1_iff_fiveSet_or_fiveSet_conjPl
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample.W1_iff_fiveSet_or_fiveSet_conjPl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T09:42:56.203373+00:00
-- url     : https://prove2.me/theorems/6e27a5f5-a8bd-5b5c-92a5-c95248a217ce
-- title:
--   Twist Choice Example: W1 iff five Set or five Set conj Pl
-- statement:
--   The Twist Choice Example construction uses the W1 iff five Set or five Set conj Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TwistChoiceExample.lean#L59-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TwistChoiceExample.lean#L59-L71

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

theorem GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample.W1_iff_fiveSet_or_fiveSet_conjPl (X : CxData A) (cr : Crd A fc) (N : IndefNum Bs) (w : HeightOneSpectrum (𝓞 K)) :
    X.W1 cr N w ↔ FiveSet X cr N w ∨ FiveSet X cr N (conjPl w) := by sorry
