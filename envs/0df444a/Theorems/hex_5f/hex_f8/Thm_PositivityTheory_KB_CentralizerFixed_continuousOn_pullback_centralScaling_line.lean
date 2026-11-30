-- Prove2me | Theorems.hex_5f.hex_f8.Thm_PositivityTheory_KB_CentralizerFixed_continuousOn_pullback_centralScaling_line
-- name    : PositivityTheory.KB.CentralizerFixed.continuousOn_pullback_centralScaling_line
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:34:02.077047+00:00
-- url     : https://prove2.me/theorems/5ff86f51-9169-5132-a085-c2ffec0c418e
-- title:
--   Centralizer Fixed: continuous On pullback central Scaling line
-- statement:
--   The Centralizer Fixed construction uses the continuous On pullback central Scaling line property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ContinuousOnPullbackCentralScalingSimplexParam.lean#L82-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ContinuousOnPullbackCentralScalingSimplexParam.lean#L82-L92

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

theorem PositivityTheory.KB.CentralizerFixed.continuousOn_pullback_centralScaling_line (hcont : Continuous fun t : InfinitePlace L → ℝ => actL (sc t : Gp L N))
    (hc : ContinuousOn ω (Pos L N)) :
    ContinuousOn (fun p : ℝ × HS L N => pb (sc (p.1 • v)) ω p.2) (Set.univ ×ˢ Pos L N) := by sorry
