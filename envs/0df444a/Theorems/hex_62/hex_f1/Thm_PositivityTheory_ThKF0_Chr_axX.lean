-- Prove2me | Theorems.hex_62.hex_f1.Thm_PositivityTheory_ThKF0_Chr_axX
-- name    : PositivityTheory.ThKF0.Chr.axX
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:38:29.12833+00:00
-- url     : https://prove2.me/theorems/62f1352c-b739-58fb-9009-cd6d2858b4bd
-- title:
--   Chr: ax X
-- statement:
--   The Chr construction uses the ax X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/LeavesX.lean#L11-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/CharacterAdmissibility/LeavesX.lean#L11-L12

import Definitions.hex_94.hex_7e.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_DetNeHerm
import Definitions.hex_47.hex_ca.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_LagrangianUniqueness_LagLine
import Definitions.hex_ed.hex_d8.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_CharacterAdmissibility_LeavesX
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Chr

theorem PositivityTheory.ThKF0.Chr.axX (hA : PositivityTheory.Mix.AdelSt) {F : Type} [Field F] [NumberField F] {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) : Ax (adeleClass F) ψ := by sorry
