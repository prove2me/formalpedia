-- Prove2me | Theorems.hex_ba.hex_8f.Thm_PositivityTheory_KB_CentralizerFixed_continuous_pullback_centralScaling_line_apply
-- name    : PositivityTheory.KB.CentralizerFixed.continuous_pullback_centralScaling_line_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:34:01.947617+00:00
-- url     : https://prove2.me/theorems/ba8fbf38-2dac-55da-82c5-82110be46b4a
-- title:
--   Centralizer Fixed: continuous pullback central Scaling line apply
-- statement:
--   The Centralizer Fixed construction uses the continuous pullback central Scaling line apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ContinuousOnPullbackCentralScalingSimplexParam.lean#L96-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ContinuousOnPullbackCentralScalingSimplexParam.lean#L96-L100

import Definitions.hex_76.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_AvCongr
import Definitions.hex_9c.hex_b9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_CentralPositiveSemidefinite_ContinuousOnPullbackCentralScalingSimplexParam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace Matrix MeasureTheory UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.CentralizerFixed
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
variable {q : ℕ} (v : InfinitePlace L → ℝ) (ω : Form (HS L N) q)
variable {v ω}

theorem PositivityTheory.KB.CentralizerFixed.continuous_pullback_centralScaling_line_apply (F1 : ContinuousOn (fun p : ℝ × HS L N => pb (sc (p.1 • v)) ω p.2) (Set.univ ×ˢ Pos L N))
    {h : HS L N} (hh : h ∈ Pos L N) : Continuous fun τ : ℝ => pb (sc (τ • v)) ω h := by sorry
