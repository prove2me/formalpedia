-- Prove2me | Theorems.hex_88.hex_76.Thm_GlobalTheory_SBHaarDelta_indicator_one_mem
-- name    : GlobalTheory.SBHaarDelta.indicator_one_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:05:32.317629+00:00
-- url     : https://prove2.me/theorems/88768158-a00b-53d5-a2ab-5e0700c422bf
-- title:
--   SBHaar Delta: indicator one mem
-- statement:
--   The SBHaar Delta construction uses the indicator one mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvertibleTranslateSchwartzFunctional.lean#L23-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvertibleTranslateSchwartzFunctional.lean#L23-L26

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_be.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarOIsAddHaar
import Definitions.hex_c6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodModelEigenContinuous
import Definitions.hex_cb.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrdQ
import Definitions.hex_08.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetEqSumIndicatorOfPeriodic
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerMemSchwartzBruhatFinitePlace
import Definitions.hex_a3.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvertibleTranslateSchwartzFunctional
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB GlobalTheory.StdPairLoc
open scoped Matrix GlobalTheory.VacAny
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.measFv GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.borelFv
open GlobalTheory GlobalTheory.SBHaarDelta
open scoped Topology

theorem GlobalTheory.SBHaarDelta.indicator_one_mem {X : Type} [TopologicalSpace X] {U : Set X} (hU : IsClopen U) (hK : IsCompact U) :
    U.indicator (fun _ => (1 : ℂ)) ∈ SB X := by sorry
