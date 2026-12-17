-- Prove2me | Theorems.hex_4b.hex_b0.Thm_GlobalTheory_BorelParam_series_smooth
-- name    : GlobalTheory.BorelParam.series_smooth
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:02:55.249055+00:00
-- url     : https://prove2.me/theorems/4bb0e47b-f3ad-555e-8577-f41f5b443332
-- title:
--   Borel Param: series smooth
-- statement:
--   The Borel Param construction uses the series smooth property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormIteratedFDerivScaleSnd.lean#L63-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NormIteratedFDerivScaleSnd.lean#L63-L79

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_d2.hex_25.Def_ReciprocityTheory_L2DbarEstimates_Localization_ChartA
import Definitions.hex_bc.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormIteratedFDerivScaleSnd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Function
open scoped ContDiff
open GlobalTheory GlobalTheory.BorelParam
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem GlobalTheory.BorelParam.series_smooth [CompleteSpace G] (h : ℕ → E → G) (hh : ∀ i, ContDiff ℝ ∞ (h i)) (B : ℕ → ℕ → ℝ)
    (hB : ∀ k i x, ‖iteratedFDeriv ℝ k (h i) x‖ ≤ B k i)
    (hB2 : ∀ k i, k < i → B k i ≤ (1 / 2 : ℝ) ^ i) :
    ContDiff ℝ ∞ (fun x => ∑' i, h i x) ∧ ∀ (k : ℕ) x w,
      iteratedFDeriv ℝ k (fun x => ∑' i, h i x) x w = ∑' i, iteratedFDeriv ℝ k (h i) x w := by sorry
