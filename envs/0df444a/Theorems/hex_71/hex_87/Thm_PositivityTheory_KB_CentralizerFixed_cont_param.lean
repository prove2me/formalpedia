-- Prove2me | Theorems.hex_71.hex_87.Thm_PositivityTheory_KB_CentralizerFixed_cont_param
-- name    : PositivityTheory.KB.CentralizerFixed.cont_param
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:34:00.27361+00:00
-- url     : https://prove2.me/theorems/7187bd5a-6b8c-5998-bd7c-066ebf15dd7a
-- title:
--   Centralizer Fixed: cont param
-- statement:
--   The Centralizer Fixed construction uses the cont param property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ContinuousOnPullbackCentralScalingSimplexParam.lean#L27-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ContinuousOnPullbackCentralScalingSimplexParam.lean#L27-L51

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

theorem PositivityTheory.KB.CentralizerFixed.cont_param {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] {n : ℕ}
    {f : ℝ → (Fin n → ℝ) → E} {s : Set (Fin n → ℝ)} (hs : IsCompact s) (hsm : MeasurableSet s)
    (hf : ContinuousOn (fun p : ℝ × (Fin n → ℝ) => f p.1 p.2) (Set.univ ×ˢ s)) :
    Continuous fun x => ∫ y in s, f x y := by sorry
