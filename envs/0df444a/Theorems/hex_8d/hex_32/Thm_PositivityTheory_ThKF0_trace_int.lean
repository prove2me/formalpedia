-- Prove2me | Theorems.hex_8d.hex_32.Thm_PositivityTheory_ThKF0_trace_int
-- name    : PositivityTheory.ThKF0.trace_int
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T20:49:24.396388+00:00
-- url     : https://prove2.me/theorems/8d3240ce-04c3-513e-ad52-77c1362791bd
-- title:
--   Th KF0: trace int
-- statement:
--   The Th KF0 construction uses the trace int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/WeilRepRationalSupportCommonDenominator.lean#L44-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/WeilRepRationalSupportCommonDenominator.lean#L44-L58

import Definitions.hex_49.hex_28.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowHt
import Definitions.hex_03.hex_45.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_GrowFin
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_24.hex_34.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_WeilRepRationalSupportCommonDenominator
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct NNReal Matrix
open scoped Classical
open PositivityTheory PositivityTheory.ThKF0
open Grow

theorem PositivityTheory.ThKF0.trace_int {F : Type} [Field F] [NumberField F] {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (a : F)
    (h : ψ (0, (algebraMap F (AF F) a).2) = 1) : ∃ z : ℤ, Algebra.trace ℚ F a = z := by sorry
