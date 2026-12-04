-- Prove2me | Theorems.hex_a7.hex_b5.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_Examples__refInputs_18af80fbfe3d
-- name    : P2M_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_Examples__refInputs_18af80fbfe3d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:46.647538+00:00
-- url     : https://prove2.me/theorems/a7b5013a-410c-5ac0-8d9d-d79fa684bf0f
-- title:
--   P2 M Global Theory Indefinite Row Side Full Hecke Twist Choice Example Examples  ref Inputs 18af80fbfe3d: P2 M Global Theory Indefinite Row Side Full Hecke Twist Choice Example Examples  ref Inputs 18
-- statement:
--   The P2 M Global Theory Indefinite Row Side Full Hecke Twist Choice Example Examples  ref Inputs 18af80fbfe3d construction uses the P2 M Global Theory Indefinite Row Side Full Hecke Twist Choice Example Examples  ref Inputs 18af80fbfe3d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TwistChoiceExample.lean#L184-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TwistChoiceExample.lean#L184-L209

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
open GlobalTheory.IndefiniteRowSideFullHecke.TwistChoiceExample.Examples₂
variable (K) (v0 : InfinitePlace K)

theorem P2M_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_Examples__refInputs_18af80fbfe3d : RefInputs (cx K v0) (crd K v0) := by sorry

alias «GlobalTheory».«IndefiniteRowSideFullHecke».«TwistChoiceExample».«Examples₂».«refInputs» := P2M_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_Examples__refInputs_18af80fbfe3d
