-- Prove2me | Theorems.hex_95.hex_78.Thm_P2M_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_Examples__tC_eq_8e30b835f6d0
-- name    : P2M_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_Examples__tC_eq_8e30b835f6d0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:24.043483+00:00
-- url     : https://prove2.me/theorems/95782844-a241-5c95-a712-a89d590e7c22
-- title:
--   P2 M Global Theory Indefinite Row Side Full Hecke Twist Choice Example Examples  t C eq 8e30b835f6d0: P2 M Global Theory Indefinite Row Side Full Hecke Twist Choice Example Examples  t C eq 8e30b835f6
-- statement:
--   The P2 M Global Theory Indefinite Row Side Full Hecke Twist Choice Example Examples  t C eq 8e30b835f6d0 construction uses the P2 M Global Theory Indefinite Row Side Full Hecke Twist Choice Example Examples  t C eq 8e30b835f6d0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TwistChoiceExample.lean#L177-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TwistChoiceExample.lean#L177-L182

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

theorem P2M_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_Examples__tC_eq_8e30b835f6d0 (j : Unit) : (cx K v0).tC (crd K v0) false j false = lin (fun _ : Fin 1 => (1 : ℂ)) := by sorry

alias «GlobalTheory».«IndefiniteRowSideFullHecke».«TwistChoiceExample».«Examples₂».«tC_eq» := P2M_GlobalTheory_IndefiniteRowSideFullHecke_TwistChoiceExample_Examples__tC_eq_8e30b835f6d0
