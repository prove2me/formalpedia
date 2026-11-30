-- Prove2me | Theorems.hex_6d.hex_9d.Thm_GlobalTheory_WeilTieCheck_isThetaFun_transpose
-- name    : GlobalTheory.WeilTieCheck.isThetaFun_transpose
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:15:55.533511+00:00
-- url     : https://prove2.me/theorems/6d9dd193-004e-51b8-bb11-819829ee2f27
-- title:
--   Weil Tie Check: is Theta Fun transpose
-- statement:
--   The Weil Tie Check construction uses the is Theta Fun transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ExistsJunkLiftNotVanishing.lean#L54-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ExistsJunkLiftNotVanishing.lean#L54-L75

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_c9.hex_a8.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsJunkLiftNotVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.WeilTieCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.WeilTieCheck.isThetaFun_transpose (ψ : AddChar (AF D.host.F) ℂ) (V W : HSp D) (hne : V.rank ≠ W.rank) (f : WA V W → ℂ)
    (hf : IsThetaFun ψ V W f) : IsThetaFun ψ W V (fun y : WA W V => f y.transpose) := by sorry
