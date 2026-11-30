-- Prove2me | Theorems.hex_ba.hex_e3.Thm_PositivityTheory_KB_CentralizerFixed_fubini_smp
-- name    : PositivityTheory.KB.CentralizerFixed.fubini_smp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:35:05.755639+00:00
-- url     : https://prove2.me/theorems/bae37a7f-da32-4350-8faf-24313b1a6a39
-- title:
--   Centralizer Fixed: fubini smp
-- statement:
--   The Centralizer Fixed construction uses the fubini smp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ContinuousOnPullbackCentralScalingSimplexParam.lean#L53-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/CentralPositiveSemidefinite/ContinuousOnPullbackCentralScalingSimplexParam.lean#L53-L66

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

theorem PositivityTheory.KB.CentralizerFixed.fubini_smp {q : ℕ} {Φ : ℝ → (Fin q → ℝ) → ℝ}
    (hΦ : ContinuousOn (fun p : ℝ × (Fin q → ℝ) => Φ p.1 p.2) (Set.univ ×ˢ Smp q)) :
    ∫ t in Smp q, ∫ τ in (0 : ℝ)..1, Φ τ t = ∫ τ in (0 : ℝ)..1, ∫ t in Smp q, Φ τ t := by sorry
