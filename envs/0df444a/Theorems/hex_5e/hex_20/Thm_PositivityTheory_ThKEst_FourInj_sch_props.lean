-- Prove2me | Theorems.hex_5e.hex_20.Thm_PositivityTheory_ThKEst_FourInj_sch_props
-- name    : PositivityTheory.ThKEst.FourInj.sch_props
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:58:13.067084+00:00
-- url     : https://prove2.me/theorems/5e205e79-19dc-5b7f-8516-331b9752f3e9
-- title:
--   Four Inj: sch props
-- statement:
--   The Four Inj construction uses the sch props property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/FourierInj.lean#L43-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/FrameEstimates/FourierInj.lean#L43-L84

import Mathlib
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_0f.hex_cc.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FourierInjA
import Definitions.hex_fc.hex_18.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ThetaDistributionHeisenbergInvariant
import Definitions.hex_d6.hex_21.Def_Development_WeilBound_ThetaLifts_FrameEstimates_FourierInj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKEst
open scoped NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels BoundedContinuousFunction
open PositivityTheory.ThKEst.FourInj
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
open scoped Classical

theorem PositivityTheory.ThKEst.FourInj.sch_props (μ : Measure (κ → AF F)) [μ.IsAddHaarMeasure] {Φ : (κ → AF F) → ℂ} (hΦ : Φ ∈ schA F κ) :
    Continuous Φ ∧ (∃ C : ℝ, ∀ x, ‖Φ x‖ ≤ C) ∧ Integrable Φ μ := by sorry
