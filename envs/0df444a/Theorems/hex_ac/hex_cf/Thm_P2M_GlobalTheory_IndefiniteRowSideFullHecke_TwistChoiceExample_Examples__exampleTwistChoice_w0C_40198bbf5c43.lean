-- Prove2me | Theorems.hex_ac.hex_cf.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_Examples__exampleTwistChoice_w0C_40198bbf5c43
-- name    : P2M_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_Examples__exampleTwistChoice_w0C_40198bbf5c43
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:43:21.756178+00:00
-- url     : https://prove2.me/theorems/accfe8b3-465b-5316-88d8-ddf67d78cea4
-- title:
--   P2 M Global Theory Indefinite Row Side Full Hecke Twist Choice Example Examples  example Twist Choice w0 C 40198bbf5c43: P2 M Global Theory Indefinite Row Side Full Hecke Twist Choice Example Examples
-- statement:
--   The P2 M Global Theory Indefinite Row Side Full Hecke Twist Choice Example Examples  example Twist Choice w0 C 40198bbf5c43 construction uses the P2 M Global Theory Indefinite Row Side Full Hecke Twist Choice Example Examples  example Twist Choice w0 C 40198bbf5c43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TwistChoiceExample.lean#L175-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TwistChoiceExample.lean#L175-L175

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

theorem P2M_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_Examples__exampleTwistChoice_w0C_40198bbf5c43 (j : Unit) : (cx K v0).w0C false j = lin (fun _ : Fin 1 => (1 : ℂ)) := by sorry

alias «GlobalTheory».«IndefiniteRowSideFullHecke».«TwistChoiceExample».«Examples₂».«exampleTwistChoice_w0C» := P2M_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_Examples__exampleTwistChoice_w0C_40198bbf5c43
