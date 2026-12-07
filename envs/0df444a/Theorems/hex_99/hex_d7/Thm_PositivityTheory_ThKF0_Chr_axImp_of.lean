-- Prove2me | Theorems.hex_99.hex_d7.Thm_PositivityTheory_ThKF0_Chr_axImp_of
-- name    : PositivityTheory.ThKF0.Chr.axImp_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T08:28:28.617214+00:00
-- url     : https://prove2.me/theorems/99d7ff2e-2d98-513b-a80c-db28083c2244
-- title:
--   Chr: ax Imp of
-- statement:
--   The Chr construction uses the ax Imp of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/AdelicCoordinatesEvalZeroFormMemAdmissible.lean#L148-L154
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/AdelicCoordinatesEvalZeroFormMemAdmissible.lean#L148-L154

import Definitions.hex_78.hex_3f.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_ResAdm
import Definitions.hex_0a.hex_95.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_ExistsNeOfSurjOn
import Definitions.hex_79.hex_7c.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_RealTest
import Definitions.hex_9b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroMemSchA
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_11.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdelicSchwartzNeZeroAtOrigin
import Definitions.hex_60.hex_93.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_AdelicCoordinatesEvalZeroFormMemAdmissible
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix Classical
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Chr
variable {F : Type} [Field F] [NumberField F] {ψ : AddChar (AF F) ℂ}

theorem PositivityTheory.ThKF0.Chr.axImp_of (h : PositivityTheory.Mix.AdelSt) (hψ : IsStd ψ) : AxImp (adeleClass F) ψ := by sorry
