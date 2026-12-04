-- Prove2me | Theorems.hex_d4.hex_a5.Thm_PositivityTheory_ThKF0_Line_chirp_tg
-- name    : PositivityTheory.ThKF0.Line.chirp_tg
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:02:21.385024+00:00
-- url     : https://prove2.me/theorems/d4a5e7ef-4db2-5ce2-8781-709b5fbf695d
-- title:
--   Line: chirp tg
-- statement:
--   The Line construction uses the chirp tg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvLine.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/EvLine.lean#L18-L21

import Definitions.hex_1e.hex_be.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_NormIteratedFDerivIdLeOneAdd
import Definitions.hex_80.hex_44.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_BoundMulTranslate
import Definitions.hex_eb.hex_0f.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_EvLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct SchwartzMap LineDeriv
open PositivityTheory PositivityTheory.ThKF0 PositivityTheory.ThKF0.Line
open PositivityTheory.ThKF0.Lib
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem PositivityTheory.ThKF0.Line.chirp_tg (c : ℝ) {q : V → ℝ} (hq : q.HasTemperateGrowth) : (chirp c q).HasTemperateGrowth := by sorry
